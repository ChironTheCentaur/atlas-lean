/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.Chi3MaxwellPolar3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.Chi3MaxwellPolar3D`

Axiom guards for polarization with a tensor (rung R3 of the χ⁽³⁾ line), a check that the
phase average is stated for R0's frozen `polT`, and that Lemma P uses R0's `TDataClose`.
-/

open Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D
open MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D.phase_avg3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_avg3

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D.phase_avgT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_avgT

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.greenT_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenT_data

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.norm_greenT_data_le_of_maxData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_greenT_data_le_of_maxData

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.exists_sharp_sizeT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_sharp_sizeT

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.norm_polT_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_polT_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.lemmaET' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lemmaET

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.phase_avg_IT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_avg_IT

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.lemmaPT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lemmaPT

/-! The phase average is about R0's `polT` and the weights of Theorem K. -/
example (χ : Tens4) (x : R3) (Ea Eb Ec E0 : Fin 3 → ℂ) :
    (1 / 64 : ℂ) * ∑ θ : Fin 4 × Fin 4 × Fin 4, wTh θ * dotC (polT χ x (vTh Ea Eb Ec θ)) E0 =
      ∑ i, ∑ j, ∑ k, ∑ l, (χ x i j k l : ℂ) * E0 i * (Ea j * Ec l + Ec j * Ea l) * star (Eb k) :=
  phase_avgT χ x Ea Eb Ec E0

/-! Lemma P consumes R0's frozen data hypothesis. -/
example {k ρ₀ r₀ δ : ℝ} {χ χ' : Tens4} (h : TDataClose k ρ₀ r₀ δ χ χ') :
    ∀ v, IsMaxData k v → C4LeV v ρ₀ → ∃ u u', IsSmallSolT χ k r₀ v u ∧
      IsSmallSolT χ' k r₀ v u' ∧ tanCurlSq (fun x => u x - u' x) ≤ δ ^ 2 := h
