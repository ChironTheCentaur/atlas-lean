/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuadGradPolar3D

/-!
# Tests for rung R4 (Lemmas E and P): axiom guards, statements, concrete checks
-/

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open Set Real

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.exists_isSmallSol_bound_of_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSol_bound_of_rep

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.exists_isSmallSol_C3_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSol_C3_bound

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.abs_entry_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_entry_le

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.abs_bBil_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_bBil_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.lemmaE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lemmaE

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.bBil_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bBil_polar

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.c3Le_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms c3Le_lin

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.lemmaP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lemmaP


/-- Lemma P, restated. -/
example {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∃ E : ℝ, 0 ≤ E ∧ ∀ P₁ P₂ : QGCoeff, QGClass a M P₁ → QGClass a M P₂ →
      ∀ ρ₀ δ : ℝ, 0 ≤ δ → QGDataClose ρ₀ r₀ δ P₁ P₂ →
      ∀ v₁ v₂ : R3 → ℝ, IsEntireHarmonic v₁ → IsEntireHarmonic v₂ →
      ∀ ρ ε : ℝ, 0 ≤ ρ → 0 < ε → C3Le v₁ ρ → C3Le v₂ ρ → 2 * ε * ρ ≤ ρ₁ → 2 * ε * ρ ≤ ρ₀ →
      ∀ (v₀ : R3 → ℝ) (S : ℝ), ContDiff ℝ 2 v₀ → (∀ x, lap v₀ x = 0) →
        (∀ x ∈ cubeQ, |v₀ x| ≤ S) →
        4 * ε ^ 2 * |(∫ x in cubeQ, bBil P₁ v₁ v₂ x * v₀ x) - ∫ x in cubeQ, bBil P₂ v₁ v₂ x * v₀ x| ≤
          2 * δ * √(faceL2Sq v₀) + 4 * E * (2 * ε * ρ) ^ 3 * S :=
  lemmaP ha ha2 M hr₀

/-- Lemma E data, restated: small solutions within `Kρ²` of the datum in `C¹`. -/
example {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ 1 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ P : QGCoeff, QGClass a M P →
      ∀ v : R3 → ℝ, IsEntireHarmonic v → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ρ₁ → C3Le v ρ →
        ∃ u, IsSmallSol P r₀ v u ∧ ∀ x, |u x - v x| ≤ K * ρ ^ 2 ∧
          ∀ j, |pd j u x - pd j v x| ≤ K * ρ ^ 2 :=
  exists_isSmallSol_C3_bound ha ha2 M hr₀

/-- The trilinear form is the one in `trilin`. -/
example (P : QGCoeff) (v₀ v₁ v₂ : R3 → ℝ) :
    trilin P v₀ v₁ v₂ = ∫ x in cubeQ, bBil P v₁ v₂ x * v₀ x := rfl

/-- Concrete polarization check (A = 0, q = 1): `(εf+εg)² − (εf−εg)² = 4ε²fg`. -/
example (ε : ℝ) (x : R3) :
    bBil ⟨fun _ _ _ => 0, fun _ => 1⟩ (fun y => ε * y 0 + ε * y 1) (fun y => ε * y 0 + ε * y 1) x -
      bBil ⟨fun _ _ _ => 0, fun _ => 1⟩ (fun y => ε * y 0 + -ε * y 1)
        (fun y => ε * y 0 + -ε * y 1) x = 4 * ε ^ 2 * (x 0 * x 1) := by
  have h := bBil_polar (P := ⟨fun _ _ _ => 0, fun _ => 1⟩) (fun _ _ => rfl)
    (f := fun y : R3 => y 0) (g := fun y : R3 => y 1) (differentiable_apply 0)
    (differentiable_apply 1) ε x
  rw [h]; simp [bBil]

/-- Non-vacuity of the other hypotheses: with `P₁ = P₂ = 0`, `v₁ = v₂ = v₀ = 0`, every hypothesis
of Lemma P except `D(δ)` is discharged here (`D(δ)` is taken as given, as in the frozen theorem). -/
example {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : QGDataClose 1 1 δ zeroCoeff zeroCoeff) : True := by
  obtain ⟨ρ₁, hρ₁, E, hE, h⟩ := lemmaP ha ha2 M (r₀ := 1) one_pos
  have hz : IsEntireHarmonic (fun _ => (0 : ℝ)) := ⟨contDiff_const, fun x => by rw [lap_zero]⟩
  have hc : C3Le (fun _ => (0 : ℝ)) 0 := fun x _ n _ => by simp
  have := h zeroCoeff zeroCoeff (qgClass_zero a M) (qgClass_zero a M) 1 δ hδ hD _ _ hz hz 0 1
    le_rfl one_pos hc hc (by simp [hρ₁.le]) (by norm_num) _ 0 contDiff_const (fun x => by rw [lap_zero])
      (fun _ _ => by simp)
  trivial
