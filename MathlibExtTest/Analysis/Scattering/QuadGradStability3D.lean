/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuadGradStability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.QuadGradStability3D`

Axiom guards for the non-vacuity results, and `rfl` twins freezing `QuadGradStabThmQ` and every
definition it depends on. Later rungs must prove exactly this statement.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradStability3D.qgClass_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qgClass_zero

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradStability3D.exists_qgClass_q_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_qgClass_q_ne_zero

/-! ## Frozen statement (Theorem Q) -/

example : QuadGradStabThmQ =
    ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ →
      ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
        ∀ P₁ P₂ : QGCoeff, QGClass a M P₁ → QGClass a M P₂ →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → QGDataClose ρ₀ r₀ δ P₁ P₂ →
          coeffL2Diff P₁ P₂ ≤ C * Real.log (1 / δ) ^ (-2 : ℝ) := rfl

example : cubeQ = Set.pi univ fun _ => Ioo 0 π := rfl
example : cubeQc = Set.pi univ fun _ => Icc 0 π := rfl
example (a : ℝ) : cubeK a = Set.pi univ fun _ => Icc a (π - a) := rfl
example (i : Fin 3) (f : R3 → ℝ) (x : R3) : pd i f x = fderiv ℝ f x (Pi.single i 1) := rfl
example (i : Fin 3) (f : R3 → ℝ) (x : R3) :
    pdW i f x = fderivWithin ℝ f cubeQc x (Pi.single i 1) := rfl
example (f : R3 → ℝ) (x : R3) : lap f x = ∑ i, pd i (pd i f) x := rfl
example (f : R3 → ℝ) (x : R3) : lapW f x = ∑ i, pdW i (pdW i f) x := rfl
example (a M : ℝ) (f : R3 → ℝ) :
    EntryOK a M f = (ContDiff ℝ 2 f ∧ tsupport f ⊆ cubeK a ∧ ∫ x, (lap f x) ^ 2 ≤ M ^ 2) := rfl
example (a M : ℝ) (P : QGCoeff) : QGClass a M P =
    ((∀ i j, P.A i j = P.A j i) ∧ (∀ i j, EntryOK a M (P.A i j)) ∧ EntryOK a M P.q) := rfl
example (P : QGCoeff) (u : R3 → ℝ) (x : R3) : bForm P u x =
    (∑ i, ∑ j, P.A i j x * pdW i u x * pdW j u x) + P.q x * u x ^ 2 := rfl
example (v : R3 → ℝ) : IsEntireHarmonic v = (ContDiff ℝ 3 v ∧ ∀ x, lap v x = 0) := rfl
example (v : R3 → ℝ) (ρ : ℝ) :
    C3Le v ρ = ∀ x ∈ cubeQc, ∀ n ≤ 3, ‖iteratedFDeriv ℝ n v x‖ ≤ ρ := rfl
example (w : R3 → ℝ) (k : Fin 3 → ℤ) :
    sineCoeff w k = (1 / π ^ 3) * ∫ x in cubeQ, w x * ∏ i, Real.sin (k i * x i) := rfl
example (k : Fin 3 → ℤ) : kNorm k = √(∑ i, ((k i : ℝ)) ^ 2) := rfl
example (w : R3 → ℝ) (r : ℝ) : XNormLe w r =
    (Summable (fun k => kNorm k * |sineCoeff w k|) ∧ ∑' k, kNorm k * |sineCoeff w k| ≤ r) := rfl
example (P : QGCoeff) (r₀ : ℝ) (v u : R3 → ℝ) : IsSmallSol P r₀ v u =
    (ContDiffOn ℝ 2 u cubeQc ∧ (∀ x ∈ cubeQ, -lapW u x + bForm P u x = 0) ∧
      (∀ x ∈ cubeQc \ cubeQ, u x = v x) ∧ XNormLe (fun x => u x - v x) r₀) := rfl
example (f : R3 → ℝ) : faceSq f = ∑ i : Fin 3,
    ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), (pdW i f (Fin.insertNth i 0 y)) ^ 2) +
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), (pdW i f (Fin.insertNth i π y)) ^ 2) := rfl
example (ρ₀ r₀ δ : ℝ) (P₁ P₂ : QGCoeff) : QGDataClose ρ₀ r₀ δ P₁ P₂ =
    ∀ v, IsEntireHarmonic v → C3Le v ρ₀ → ∀ u₁ u₂, IsSmallSol P₁ r₀ v u₁ →
      IsSmallSol P₂ r₀ v u₂ → faceSq (fun x => u₁ x - u₂ x) ≤ δ ^ 2 := rfl
example (P₁ P₂ : QGCoeff) : coeffL2Diff P₁ P₂ =
    √(∑ i, ∑ j, ∫ x in cubeQ, (P₁.A i j x - P₂.A i j x) ^ 2) +
      √(∫ x in cubeQ, (P₁.q x - P₂.q x) ^ 2) := rfl
