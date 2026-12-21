/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP109
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A04aCore
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A04aGapPC

/-!
# Tile `b3a_04a` from the parent continuum `pcp109` + tile gap boxes
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b3a_04a_excluded_sem.{u, v} {ds de : ℝ}
    (hs0 : (2585 : ℝ) / 5000 ≤ ds) (hs1 : ds ≤ (2592 : ℝ) / 5000)
    (he0 : (6120 : ℝ) / 5000 ≤ de) (he1 : de ≤ (6135 : ℝ) / 5000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de := by
  have hδ0M : b3a_04a_δ0I.Mem s35_scale
      (((6120 + 6135 - (2585 + 2592) : ℤ) : ℝ) / ((2 * 5000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b3a_04a_hδI.Mem s35_scale
      (((6135 - 6120 + (2592 - 2585) : ℤ) : ℝ) / ((2 * 5000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT :=
    checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses b3a_04a_pmT_ok
  have hst :=
    checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses b3a_04a_strip_ok
  have hddT :=
    checkDdTableC3_encloses (by decide) hδ0M hhδM hst b3a_04a_ddT_ok
  have hrpT :=
    checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b3a_04a_rpT_ok
  have hα : b3a_04a_alpha = pcp109_alpha := by funext i; fin_cases i <;> rfl
  have b3a_04a_od2_g0' := b3a_04a_od2_g0
  rw [hα] at b3a_04a_od2_g0'
  have b3a_04a_od3_g0' := b3a_04a_od3_g0
  rw [hα] at b3a_04a_od3_g0'
  have hEs : OnRect 2585 2592 6120 6135 5000 (fun ds de => ∀ ℓ : ℕ, Even ℓ →
      EvenFromSem 11 (by decide) 10000000000000000000000000 pcp109_alpha 48 1 ℓ
        (if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)) 1 ds de) :=
    evenAllOn_of_spins (by decide) (by decide) 24 (by decide) fun idx hidx =>
    match idx with
    | 0 =>
      evenFromOn_start (aN := 48) (aD := 16) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev0_s0.mono (by decide))
        (evenFromOn_tail (aN := 3072) (aD := 64)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 1 =>
      evenFromOn_start (aN := 96) (aD := 32) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev2_s0.mono (by decide))
        (evenFromOn_tail (aN := 1536) (aD := 32)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 2 =>
      evenFromOn_start (aN := 320) (aD := 64) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev4_s0.mono (by decide))
        (evenFromOn_tail (aN := 6144) (aD := 128)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 3 =>
      evenFromOn_start (aN := 448) (aD := 64) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev6_s0.mono (by decide))
        (evenFromOn_tail (aN := 6144) (aD := 128)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 4 =>
      evenFromOn_start (aN := 144) (aD := 16) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev8_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 5 =>
      evenFromOn_start (aN := 88) (aD := 8) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev10_s0.mono (by decide))
        (evenFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 6 =>
      evenFromOn_start (aN := 52) (aD := 4) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev12_s0.mono (by decide))
        (evenFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 7 =>
      evenFromOn_start (aN := 30) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev14_s0.mono (by decide))
        (evenFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 8 =>
      evenFromOn_start (aN := 34) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev16_s0.mono (by decide))
        (evenFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 9 =>
      evenFromOn_start (aN := 38) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev18_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 10 =>
      evenFromOn_start (aN := 42) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev20_s0.mono (by decide))
        (evenFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 11 =>
      evenFromOn_start (aN := 46) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev22_s0.mono (by decide))
        (evenFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 12 =>
      evenFromOn_start (aN := 25) (aD := 1) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev24_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 13 =>
      evenFromOn_start (aN := 27) (aD := 1) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev26_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 14 =>
      evenFromOn_start (aN := 29) (aD := 1) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev28_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 15 =>
      evenFromOn_start (aN := 31) (aD := 1) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev30_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 16 =>
      evenFromOn_start (aN := 33) (aD := 1) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev32_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 17 =>
      evenFromOn_start (aN := 35) (aD := 1) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev34_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 18 =>
      evenFromOn_start (aN := 37) (aD := 1) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev36_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 19 =>
      evenFromOn_start (aN := 39) (aD := 1) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev38_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 20 =>
      evenFromOn_start (aN := 41) (aD := 1) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev40_s0.mono (by decide))
        (evenFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 21 =>
      evenFromOn_start (aN := 43) (aD := 1) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev42_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 22 =>
      evenFromOn_start (aN := 45) (aD := 1) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev44_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 23 =>
      evenFromOn_start (aN := 47) (aD := 1) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp109_ev46_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | _ + 24 => absurd hidx (by omega)
  have hOs : OnRect 2585 2592 6120 6135 5000 (fun ds de => ∀ ℓ : ℕ,
      OddFromSem 11 (by decide) 10000000000000000000000000 pcp109_alpha 48 1 ℓ
        (if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)) 1 ds de) :=
    oddAllOn_of_spins (by decide) 47 (by decide) fun ℓ hℓ =>
    match ℓ with
    | 0 =>
      oddFromOn_start (aN := 96) (aD := 32) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od0_s0.mono (by decide))
        (oddFromOn_tail (aN := 1536) (aD := 32)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 1 =>
      oddFromOn_start (aN := 128) (aD := 64) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od1_s0.mono (by decide))
        (oddFromOn_tail (aN := 3072) (aD := 64)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 2 =>
      oddFromOn_start (aN := 48) (aD := 16) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od2_s0.mono (by decide))
        (oddFromOn_cons (by decide) (by decide)
        (b3a_04a_od2_g0')
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od2_s1.mono (by decide))
        (oddFromOn_tail (aN := 49152) (aD := 1024)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 3 =>
      oddFromOn_start (aN := 128) (aD := 32) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od3_s0.mono (by decide))
        (oddFromOn_cons (by decide) (by decide)
        (b3a_04a_od3_g0')
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od3_s1.mono (by decide))
        (oddFromOn_tail (aN := 24576) (aD := 512)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 4 =>
      oddFromOn_start (aN := 40) (aD := 8) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od4_s0.mono (by decide))
        (oddFromOn_tail (aN := 1536) (aD := 32)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 5 =>
      oddFromOn_start (aN := 48) (aD := 8) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od5_s0.mono (by decide))
        (oddFromOn_tail (aN := 3072) (aD := 64)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 6 =>
      oddFromOn_start (aN := 112) (aD := 16) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od6_s0.mono (by decide))
        (oddFromOn_tail (aN := 1536) (aD := 32)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 7 =>
      oddFromOn_start (aN := 64) (aD := 8) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od7_s0.mono (by decide))
        (oddFromOn_tail (aN := 768) (aD := 16)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 8 =>
      oddFromOn_start (aN := 72) (aD := 8) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od8_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 9 =>
      oddFromOn_start (aN := 80) (aD := 8) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od9_s0.mono (by decide))
        (oddFromOn_tail (aN := 768) (aD := 16)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 10 =>
      oddFromOn_start (aN := 44) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od10_s0.mono (by decide))
        (oddFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 11 =>
      oddFromOn_start (aN := 48) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od11_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 12 =>
      oddFromOn_start (aN := 52) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od12_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 13 =>
      oddFromOn_start (aN := 56) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od13_s0.mono (by decide))
        (oddFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 14 =>
      oddFromOn_start (aN := 30) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od14_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 15 =>
      oddFromOn_start (aN := 32) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od15_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 16 =>
      oddFromOn_start (aN := 34) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od16_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 17 =>
      oddFromOn_start (aN := 36) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od17_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 18 =>
      oddFromOn_start (aN := 38) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od18_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 19 =>
      oddFromOn_start (aN := 40) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od19_s0.mono (by decide))
        (oddFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 20 =>
      oddFromOn_start (aN := 42) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od20_s0.mono (by decide))
        (oddFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 21 =>
      oddFromOn_start (aN := 44) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od21_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 22 =>
      oddFromOn_start (aN := 46) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od22_s0.mono (by decide))
        (oddFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 23 =>
      oddFromOn_start (aN := 48) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od23_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 24 =>
      oddFromOn_start (aN := 50) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od24_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 25 =>
      oddFromOn_start (aN := 52) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od25_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 26 =>
      oddFromOn_start (aN := 54) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od26_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 27 =>
      oddFromOn_start (aN := 56) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od27_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 28 =>
      oddFromOn_start (aN := 58) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od28_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 29 =>
      oddFromOn_start (aN := 60) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od29_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 30 =>
      oddFromOn_start (aN := 62) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od30_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 31 =>
      oddFromOn_start (aN := 64) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od31_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 32 =>
      oddFromOn_start (aN := 66) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od32_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 33 =>
      oddFromOn_start (aN := 68) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od33_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 34 =>
      oddFromOn_start (aN := 70) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od34_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 35 =>
      oddFromOn_start (aN := 72) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od35_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 36 =>
      oddFromOn_start (aN := 74) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od36_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 37 =>
      oddFromOn_start (aN := 76) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od37_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 38 =>
      oddFromOn_start (aN := 78) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od38_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 39 =>
      oddFromOn_start (aN := 80) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od39_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 40 =>
      oddFromOn_start (aN := 82) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od40_s0.mono (by decide))
        (oddFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 41 =>
      oddFromOn_start (aN := 84) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od41_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 42 =>
      oddFromOn_start (aN := 86) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od42_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 43 =>
      oddFromOn_start (aN := 88) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od43_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 44 =>
      oddFromOn_start (aN := 90) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od44_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 45 =>
      oddFromOn_start (aN := 92) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od45_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 46 =>
      oddFromOn_start (aN := 94) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp109_od46_s0.mono (by decide))
        (oddFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | _ + 47 => absurd hℓ (by omega)
  rw [← hα] at hEs hOs
  exact not_isingMixedODE_on_rect_bi_fast_halfpole_schur_sem s35_scale 11 35 (by decide) (by decide)
    s35_sqrt2I_mem s35_roots_valid
    10000000000000000000000000 (by decide) b3a_04a_alpha e11s35_eqTableW
    b3a_04a_pmT b3a_04a_rpT
    b3a_04a_m11 b3a_04a_m12 b3a_04a_m22
      b3a_04a_pPos b3a_04a_pNeg
    b3a_04a_m11Col b3a_04a_m12Col b3a_04a_m22Col
    b3a_04a_pPosCol b3a_04a_pNegCol
    2585 2592 6120 6135 5000 (by decide) (by decide) (by decide)
    (-2) 3200 48 3200 1 b3a_04a_ws
    (by decide) (by decide) (by decide) (by decide) (by norm_num) rfl rfl
    24 48 1 1 false true
    e11s35_eqTableW_encloses hpmT hrpT b3a_04a_mat_ok b3a_04a_psi_ok
    b3a_04a_m11Col_ok b3a_04a_m12Col_ok b3a_04a_m22Col_ok
    b3a_04a_pPosCol_ok b3a_04a_pNegCol_ok
    b3a_04a_coneE_ok b3a_04a_coneP_ok b3a_04a_coneN_ok b3a_04a_id_ok
    b3a_04a_iso_ok hEs hOs
    (by push_cast; exact hs0) (by push_cast; exact hs1)
    (by push_cast; exact he0) (by push_cast; exact he1)


end Bootstrap3D
end Criticality
end Ising
end StatMech
