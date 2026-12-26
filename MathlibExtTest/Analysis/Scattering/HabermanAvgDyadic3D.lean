/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanAvgDyadic3D

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.HabermanSectorFourier3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

/-! Statement freeze (restated signatures) and axiom audit, generated from the source by twin.py. -/

example {s lam : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : 0 < lam)
    {A : R3 → ℂ} (hA : Integrable A) :
    eLpNorm (fatLow lam A) 3 volume ≤
      3 * (kerW s (𝓕⁻ (dBump : R3 → ℂ)) ^ (2 / 3 : ℝ) * ENNReal.ofReal ((lam / 2) ^ (-s)) *
        slobD s A ^ (1 / 3 : ℝ)) :=
  eLpNorm_fatLow_le (s := s) (lam := lam) (hs0 := hs0) (hs1 := hs1) (hlam := hlam) (A := A) (hA := hA)

example {a K6 Cs τ lam : ℝ} (hlam : 0 < lam) (J0 : ℕ) {A : R3 → ℂ}
    (hA : Integrable A) (ω : Metric.sphere (0 : R3) 1) :
    zSum a K6 Cs τ lam J0 A ω = zSum a K6 Cs τ lam J0 (fatLow lam A) ω :=
  zSum_fatLow (a := a) (K6 := K6) (Cs := Cs) (τ := τ) (lam := lam) (hlam := hlam) (J0 := J0) (A := A) (hA := hA) (ω := ω)

example {a K6 Cs τ lam s : ℝ} (ha3 : a ≤ 1 / 3) (hK6 : 0 ≤ K6)
    (hCs : 0 ≤ Cs) (hτ : 0 < τ) (hlam : 0 < lam) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {J0 : ℕ}
    (hJ1 : 1 ≤ habLev τ J0) {A : R3 → ℂ} (hA : Integrable A) :
    ∫⁻ ω, zSum a K6 Cs τ lam J0 A ω ∂sph ≤
      (J0 + 1 : ℕ) * ENNReal.ofReal (zConst a K6 Cs lam) *
        (3 * (kerW s (𝓕⁻ (dBump : R3 → ℂ)) ^ (2 / 3 : ℝ) * ENNReal.ofReal ((lam / 2) ^ (-s)) *
          slobD s A ^ (1 / 3 : ℝ))) ^ (3 : ℝ) :=
  lintegral_zSum_le_slob (a := a) (K6 := K6) (Cs := Cs) (τ := τ) (lam := lam) (s := s) (ha3 := ha3) (hK6 := hK6) (hCs := hCs) (hτ := hτ) (hlam := hlam) (hs0 := hs0) (hs1 := hs1) (J0 := J0) (hJ1 := hJ1) (A := A) (hA := hA)

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.fatM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fatM

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.fatLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fatLow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.norm_fatM_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fatM_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.dBumpF_ne_zero_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dBumpF_ne_zero_bounds

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.slabM_mul_fatM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms slabM_mul_fatM

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.fourier_sub_fun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_sub_fun

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.integrable_fatLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_fatLow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.continuous_fatLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_fatLow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.fourier_fatLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_fatLow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.avgOp_slabM_fatLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms avgOp_slabM_fatLow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.integrable_fatM_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_fatM_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.memLp_two_of_bdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms memLp_two_of_bdd

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.fatLow_eq_fourierInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fatLow_eq_fourierInv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.memLp_fatLow_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms memLp_fatLow_two

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.fatM_eq_pieces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fatM_eq_pieces

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.fatLow_eq_pieces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fatLow_eq_pieces

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.continuous_lpPiece' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_lpPiece

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.eLpNorm_fatLow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_fatLow_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.zSum_fatLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zSum_fatLow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.lintegral_zSum_le_slob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_zSum_le_slob

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
