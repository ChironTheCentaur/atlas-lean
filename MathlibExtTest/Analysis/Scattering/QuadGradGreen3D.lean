/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuadGradGreen3D

/-!
# Tests for rung R2 (Green identity, Lemma G): axiom guards, statements, a concrete check
-/

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open Set

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.green_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms green_cube

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.lemmaG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lemmaG

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.abs_pairing_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_pairing_le

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.abs_pairing_le_of_dataClose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_pairing_le_of_dataClose

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.le_sqrt_mul_sqrt_of_forall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_sqrt_mul_sqrt_of_forall

/-- Lemma G with `D(δ)`, restated. -/
example {ρ₀ r₀ δ : ℝ} {P₁ P₂ : QGCoeff} (hD : QGDataClose ρ₀ r₀ δ P₁ P₂) (hδ : 0 ≤ δ)
    {v : R3 → ℝ} (hv : IsEntireHarmonic v) (hvρ : C3Le v ρ₀) {u₁ u₂ : R3 → ℝ}
    (h₁ : IsSmallSol P₁ r₀ v u₁) (h₂ : IsSmallSol P₂ r₀ v u₂) {v₀ : R3 → ℝ}
    (hv₀ : ContDiff ℝ 2 v₀) (hharm : ∀ x, lap v₀ x = 0) :
    |∫ x in cubeQ, (bForm P₁ u₁ x - bForm P₂ u₂ x) * v₀ x| ≤ δ * √(faceL2Sq v₀) :=
  abs_pairing_le_of_dataClose hD hδ hv hvρ h₁ h₂ hv₀ hharm

/-- Green's identity, restated. -/
example {u w : R3 → ℝ} (hu : ContDiffOn ℝ 2 u cubeQc) (hw : ContDiffOn ℝ 2 w cubeQc) :
    ∫ x in cubeQ, (lapW u x * w x - u x * lapW w x) =
      ∑ i : Fin 3, ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => Real.pi),
          gFlux u w i (Fin.insertNth i Real.pi y)) -
        ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => Real.pi), gFlux u w i (Fin.insertNth i 0 y)) :=
  green_cube hu hw
