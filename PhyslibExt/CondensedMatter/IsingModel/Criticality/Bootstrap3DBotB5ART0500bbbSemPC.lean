/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbbCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP022
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbbCore
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbbGapPC

/-!
# Tile `b5art5_00bbb` from the parent continuum `pcp022` + tile gap boxes
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem b5art5_00bbb_excluded_sem.{u, v} {ds de : ℝ}
    (hs0 : (124332 : ℝ) / 240000 ≤ ds) (hs1 : ds ≤ (124416 : ℝ) / 240000)
    (he0 : (331955 : ℝ) / 240000 ≤ de) (he1 : de ≤ (332040 : ℝ) / 240000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de := by
  have hδ0M : b5art5_00bbb_δ0I.Mem s35_scale
      (((331955 + 332040 - (124332 + 124416) : ℤ) : ℝ) / ((2 * 240000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b5art5_00bbb_hδI.Mem s35_scale
      (((332040 - 331955 + (124416 - 124332) : ℤ) : ℝ) / ((2 * 240000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT :=
    checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses b5art5_00bbb_pmT_ok
  have hst :=
    checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses b5art5_00bbb_strip_ok
  have hddT :=
    checkDdTableC3_encloses (by decide) hδ0M hhδM hst b5art5_00bbb_ddT_ok
  have hrpT :=
    checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b5art5_00bbb_rpT_ok
  have hα : b5art5_00bbb_alpha = pcp022_alpha := by funext i; fin_cases i <;> rfl
  have b5art5_00bbb_ev0_g0' := b5art5_00bbb_ev0_g0
  rw [hα] at b5art5_00bbb_ev0_g0'
  have b5art5_00bbb_ev2_g0' := b5art5_00bbb_ev2_g0
  rw [hα] at b5art5_00bbb_ev2_g0'
  have b5art5_00bbb_ev2_g1' := b5art5_00bbb_ev2_g1
  rw [hα] at b5art5_00bbb_ev2_g1'
  have b5art5_00bbb_ev4_g0' := b5art5_00bbb_ev4_g0
  rw [hα] at b5art5_00bbb_ev4_g0'
  have b5art5_00bbb_ev4_g1' := b5art5_00bbb_ev4_g1
  rw [hα] at b5art5_00bbb_ev4_g1'
  have b5art5_00bbb_ev6_g0' := b5art5_00bbb_ev6_g0
  rw [hα] at b5art5_00bbb_ev6_g0'
  have b5art5_00bbb_ev6_g1' := b5art5_00bbb_ev6_g1
  rw [hα] at b5art5_00bbb_ev6_g1'
  have b5art5_00bbb_od0_g0' := b5art5_00bbb_od0_g0
  rw [hα] at b5art5_00bbb_od0_g0'
  have b5art5_00bbb_od0_g1' := b5art5_00bbb_od0_g1
  rw [hα] at b5art5_00bbb_od0_g1'
  have b5art5_00bbb_od1_g0' := b5art5_00bbb_od1_g0
  rw [hα] at b5art5_00bbb_od1_g0'
  have b5art5_00bbb_od2_g0' := b5art5_00bbb_od2_g0
  rw [hα] at b5art5_00bbb_od2_g0'
  have b5art5_00bbb_od3_g0' := b5art5_00bbb_od3_g0
  rw [hα] at b5art5_00bbb_od3_g0'
  have b5art5_00bbb_od4_g0' := b5art5_00bbb_od4_g0
  rw [hα] at b5art5_00bbb_od4_g0'
  have b5art5_00bbb_od5_g0' := b5art5_00bbb_od5_g0
  rw [hα] at b5art5_00bbb_od5_g0'
  have b5art5_00bbb_od6_g0' := b5art5_00bbb_od6_g0
  rw [hα] at b5art5_00bbb_od6_g0'
  have b5art5_00bbb_od7_g0' := b5art5_00bbb_od7_g0
  rw [hα] at b5art5_00bbb_od7_g0'
  have b5art5_00bbb_od8_g0' := b5art5_00bbb_od8_g0
  rw [hα] at b5art5_00bbb_od8_g0'
  have hEs : OnRect 124332 124416 331955 332040 240000 (fun ds de => ∀ ℓ : ℕ, Even ℓ →
      EvenFromSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 ℓ
        (if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)) 1 ds de) :=
    evenAllOn_of_spins (by decide) (by decide) 24 (by decide) fun idx hidx =>
    match idx with
    | 0 =>
      evenFromOn_start (aN := 768) (aD := 256) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (b5art5_00bbb_ev0_g0')
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev0_s0.mono (by decide))
        (evenFromOn_tail (aN := 3072) (aD := 64)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 1 =>
      evenFromOn_start (aN := 3072) (aD := 1024) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (b5art5_00bbb_ev2_g0')
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev2_s0.mono (by decide))
        (evenFromOn_cons (by decide) (by decide)
        (b5art5_00bbb_ev2_g1')
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev2_s1.mono (by decide))
        (evenFromOn_tail (aN := 49152) (aD := 1024)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 2 =>
      evenFromOn_start (aN := 640) (aD := 128) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (b5art5_00bbb_ev4_g0')
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev4_s0.mono (by decide))
        (evenFromOn_cons (by decide) (by decide)
        (b5art5_00bbb_ev4_g1')
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev4_s1.mono (by decide))
        (evenFromOn_tail (aN := 24576) (aD := 512)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 3 =>
      evenFromOn_start (aN := 3584) (aD := 512) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (b5art5_00bbb_ev6_g0')
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev6_s0.mono (by decide))
        (evenFromOn_cons (by decide) (by decide)
        (b5art5_00bbb_ev6_g1')
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev6_s1.mono (by decide))
        (evenFromOn_tail (aN := 12288) (aD := 256)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 4 =>
      evenFromOn_start (aN := 1152) (aD := 128) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev8_s0.mono (by decide))
        (evenFromOn_tail (aN := 6144) (aD := 128)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 5 =>
      evenFromOn_start (aN := 176) (aD := 16) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev10_s0.mono (by decide))
        (evenFromOn_tail (aN := 768) (aD := 16)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 6 =>
      evenFromOn_start (aN := 208) (aD := 16) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev12_s0.mono (by decide))
        (evenFromOn_tail (aN := 1536) (aD := 32)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 7 =>
      evenFromOn_start (aN := 120) (aD := 8) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev14_s0.mono (by decide))
        (evenFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 8 =>
      evenFromOn_start (aN := 136) (aD := 8) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev16_s0.mono (by decide))
        (evenFromOn_tail (aN := 768) (aD := 16)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 9 =>
      evenFromOn_start (aN := 76) (aD := 4) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev18_s0.mono (by decide))
        (evenFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 10 =>
      evenFromOn_start (aN := 84) (aD := 4) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev20_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 11 =>
      evenFromOn_start (aN := 92) (aD := 4) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev22_s0.mono (by decide))
        (evenFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 12 =>
      evenFromOn_start (aN := 50) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev24_s0.mono (by decide))
        (evenFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 13 =>
      evenFromOn_start (aN := 54) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev26_s0.mono (by decide))
        (evenFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 14 =>
      evenFromOn_start (aN := 58) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev28_s0.mono (by decide))
        (evenFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 15 =>
      evenFromOn_start (aN := 62) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev30_s0.mono (by decide))
        (evenFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 16 =>
      evenFromOn_start (aN := 66) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev32_s0.mono (by decide))
        (evenFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 17 =>
      evenFromOn_start (aN := 70) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev34_s0.mono (by decide))
        (evenFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 18 =>
      evenFromOn_start (aN := 74) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev36_s0.mono (by decide))
        (evenFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 19 =>
      evenFromOn_start (aN := 78) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev38_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 20 =>
      evenFromOn_start (aN := 82) (aD := 2) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev40_s0.mono (by decide))
        (evenFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 21 =>
      evenFromOn_start (aN := 43) (aD := 1) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev42_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 22 =>
      evenFromOn_start (aN := 45) (aD := 1) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev44_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 23 =>
      evenFromOn_start (aN := 47) (aD := 1) (by decide) (by decide)
        (evenFromOn_cons (by decide) (by decide)
        (pcp022_ev46_s0.mono (by decide))
        (evenFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | _ + 24 => absurd hidx (by omega)
  have hOs : OnRect 124332 124416 331955 332040 240000 (fun ds de => ∀ ℓ : ℕ,
      OddFromSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 ℓ
        (if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)) 1 ds de) :=
    oddAllOn_of_spins (by decide) 47 (by decide) fun ℓ hℓ =>
    match ℓ with
    | 0 =>
      oddFromOn_start (aN := 3072) (aD := 1024) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (b5art5_00bbb_od0_g0')
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od0_s0.mono (by decide))
        (oddFromOn_cons (by decide) (by decide)
        (b5art5_00bbb_od0_g1')
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od0_s1.mono (by decide))
        (oddFromOn_tail (aN := 98304) (aD := 2048)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 1 =>
      oddFromOn_start (aN := 512) (aD := 256) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (b5art5_00bbb_od1_g0')
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od1_s0.mono (by decide))
        (oddFromOn_tail (aN := 3072) (aD := 64)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 2 =>
      oddFromOn_start (aN := 24) (aD := 8) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od2_s0.mono (by decide))
        (oddFromOn_cons (by decide) (by decide)
        (b5art5_00bbb_od2_g0')
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od2_s1.mono (by decide))
        (oddFromOn_tail (aN := 98304) (aD := 2048)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 3 =>
      oddFromOn_start (aN := 128) (aD := 32) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (b5art5_00bbb_od3_g0')
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od3_s0.mono (by decide))
        (oddFromOn_tail (aN := 3072) (aD := 64)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 4 =>
      oddFromOn_start (aN := 80) (aD := 16) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od4_s0.mono (by decide))
        (oddFromOn_cons (by decide) (by decide)
        (b5art5_00bbb_od4_g0')
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od4_s1.mono (by decide))
        (oddFromOn_tail (aN := 49152) (aD := 1024)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 5 =>
      oddFromOn_start (aN := 96) (aD := 16) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od5_s0.mono (by decide))
        (oddFromOn_cons (by decide) (by decide)
        (b5art5_00bbb_od5_g0')
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od5_s1.mono (by decide))
        (oddFromOn_tail (aN := 3072) (aD := 64)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 6 =>
      oddFromOn_start (aN := 112) (aD := 16) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od6_s0.mono (by decide))
        (oddFromOn_cons (by decide) (by decide)
        (b5art5_00bbb_od6_g0')
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od6_s1.mono (by decide))
        (oddFromOn_tail (aN := 98304) (aD := 2048)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 7 =>
      oddFromOn_start (aN := 128) (aD := 16) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od7_s0.mono (by decide))
        (oddFromOn_cons (by decide) (by decide)
        (b5art5_00bbb_od7_g0')
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od7_s1.mono (by decide))
        (oddFromOn_tail (aN := 24576) (aD := 512)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 8 =>
      oddFromOn_start (aN := 72) (aD := 8) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od8_s0.mono (by decide))
        (oddFromOn_cons (by decide) (by decide)
        (b5art5_00bbb_od8_g0')
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od8_s1.mono (by decide))
        (oddFromOn_tail (aN := 768) (aD := 16)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide))
        (by decide))
        (by decide)
    | 9 =>
      oddFromOn_start (aN := 160) (aD := 16) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od9_s0.mono (by decide))
        (oddFromOn_tail (aN := 3072) (aD := 64)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 10 =>
      oddFromOn_start (aN := 88) (aD := 8) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od10_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 11 =>
      oddFromOn_start (aN := 96) (aD := 8) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od11_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 12 =>
      oddFromOn_start (aN := 104) (aD := 8) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od12_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 13 =>
      oddFromOn_start (aN := 56) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od13_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 14 =>
      oddFromOn_start (aN := 120) (aD := 8) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od14_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 15 =>
      oddFromOn_start (aN := 64) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od15_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 16 =>
      oddFromOn_start (aN := 68) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od16_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 17 =>
      oddFromOn_start (aN := 72) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od17_s0.mono (by decide))
        (oddFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 18 =>
      oddFromOn_start (aN := 76) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od18_s0.mono (by decide))
        (oddFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 19 =>
      oddFromOn_start (aN := 40) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od19_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 20 =>
      oddFromOn_start (aN := 84) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od20_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 21 =>
      oddFromOn_start (aN := 44) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od21_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 22 =>
      oddFromOn_start (aN := 92) (aD := 4) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od22_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 23 =>
      oddFromOn_start (aN := 48) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od23_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 24 =>
      oddFromOn_start (aN := 50) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od24_s0.mono (by decide))
        (oddFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 25 =>
      oddFromOn_start (aN := 52) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od25_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 26 =>
      oddFromOn_start (aN := 54) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od26_s0.mono (by decide))
        (oddFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 27 =>
      oddFromOn_start (aN := 56) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od27_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 28 =>
      oddFromOn_start (aN := 58) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od28_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 29 =>
      oddFromOn_start (aN := 60) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od29_s0.mono (by decide))
        (oddFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 30 =>
      oddFromOn_start (aN := 62) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od30_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 31 =>
      oddFromOn_start (aN := 64) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od31_s0.mono (by decide))
        (oddFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 32 =>
      oddFromOn_start (aN := 66) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od32_s0.mono (by decide))
        (oddFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 33 =>
      oddFromOn_start (aN := 68) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od33_s0.mono (by decide))
        (oddFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 34 =>
      oddFromOn_start (aN := 70) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od34_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 35 =>
      oddFromOn_start (aN := 72) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od35_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 36 =>
      oddFromOn_start (aN := 74) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od36_s0.mono (by decide))
        (oddFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 37 =>
      oddFromOn_start (aN := 76) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od37_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 38 =>
      oddFromOn_start (aN := 78) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od38_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 39 =>
      oddFromOn_start (aN := 80) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od39_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 40 =>
      oddFromOn_start (aN := 82) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od40_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 41 =>
      oddFromOn_start (aN := 84) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od41_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 42 =>
      oddFromOn_start (aN := 86) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od42_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 43 =>
      oddFromOn_start (aN := 88) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od43_s0.mono (by decide))
        (oddFromOn_tail (aN := 384) (aD := 8)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 44 =>
      oddFromOn_start (aN := 90) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od44_s0.mono (by decide))
        (oddFromOn_tail (aN := 48) (aD := 1)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 45 =>
      oddFromOn_start (aN := 92) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od45_s0.mono (by decide))
        (oddFromOn_tail (aN := 192) (aD := 4)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | 46 =>
      oddFromOn_start (aN := 94) (aD := 2) (by decide) (by decide)
        (oddFromOn_cons (by decide) (by decide)
        (pcp022_od46_s0.mono (by decide))
        (oddFromOn_tail (aN := 96) (aD := 2)
          (by decide) (by decide) (by decide))
        (by decide))
        (by decide)
    | _ + 47 => absurd hℓ (by omega)
  rw [← hα] at hEs hOs
  exact not_isingMixedODE_on_rect_bi_fast_halfpole_schur_sem s35_scale 11 35 (by decide) (by decide)
    s35_sqrt2I_mem s35_roots_valid
    10000000000000000000000000 (by decide) b5art5_00bbb_alpha e11s35_eqTableW
    b5art5_00bbb_pmT b5art5_00bbb_rpT
    b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_pPos b5art5_00bbb_pNeg
    b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
    b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
    124332 124416 331955 332040 240000 (by decide) (by decide) (by decide)
    (-2) 3200 48 3200 1 b5art5_00bbb_ws
    (by decide) (by decide) (by decide) (by decide) (by norm_num) rfl rfl
    24 48 1 1 false true
    e11s35_eqTableW_encloses hpmT hrpT b5art5_00bbb_mat_ok b5art5_00bbb_psi_ok
    b5art5_00bbb_m11Col_ok b5art5_00bbb_m12Col_ok b5art5_00bbb_m22Col_ok
    b5art5_00bbb_pPosCol_ok b5art5_00bbb_pNegCol_ok
    b5art5_00bbb_coneE_ok b5art5_00bbb_coneP_ok b5art5_00bbb_coneN_ok b5art5_00bbb_id_ok
    b5art5_00bbb_iso_ok hEs hOs
    (by push_cast; exact hs0) (by push_cast; exact hs1)
    (by push_cast; exact he0) (by push_cast; exact he1)


end Bootstrap3D
end Criticality
end Ising
end StatMech
