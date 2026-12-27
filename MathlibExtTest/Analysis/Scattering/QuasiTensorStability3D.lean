/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuasiTensorStability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.QuasiTensorStability3D`

Axiom guards for the non-vacuity results, and `rfl` twins freezing `QuasiTensorStabThmT` and every
definition it adds. Later rungs must prove exactly this statement.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorStability3D

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorStability3D.tClass_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tClass_zero

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorStability3D.exists_tClass_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tClass_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorStability3D.tNeumannClose_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tNeumannClose_zero

/-! ## Frozen statement (Theorem T) -/

example : QuasiTensorStabThmT =
    ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M →
      ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
        ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
          ∀ N : ℕ, ∀ P P' : TCoeff (N + 1), TClass a M (N + 1) P → TClass a M (N + 1) P' →
          ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → TNeumannClose ρ₀ r₀ δ P P' →
            a1L2Diff P P' ≤ C * Real.log (1 / δ) ^ (-3 : ℝ) := rfl

example (N : ℕ) : TCoeff N = (Fin N → Fin 3 → Fin 3 → R3 → ℝ) := rfl
example (a M : ℝ) (f : R3 → ℝ) : TEntryOK a M f = (ContDiff ℝ 3 f ∧ tsupport f ⊆ cubeK a ∧
    ∫ x, (lap f x) ^ 2 ≤ M ^ 2 ∧ ∀ j, ∫ x, (lap (pd j f) x) ^ 2 ≤ M ^ 2) := rfl
example (a M : ℝ) (N : ℕ) (P : TCoeff N) : TClass a M N P =
    ((∀ k i j, P k i j = P k j i) ∧ ∀ k i j, TEntryOK a M (P k i j)) := rfl
example (N : ℕ) (P : TCoeff N) (u : R3 → ℝ) (i : Fin 3) (x : R3) :
    tFlux P u i x = ∑ k : Fin N, ∑ j : Fin 3, u x ^ (k.val + 1) * P k i j x * pdW j u x := rfl
example (v : R3 → ℝ) : IsHarmData v = (ContDiff ℝ 4 v ∧ ∀ x, lap v x = 0) := rfl
example (v : R3 → ℝ) (ρ : ℝ) :
    C4Le v ρ = ∀ x ∈ cubeQc, ∀ n ≤ 4, ‖iteratedFDeriv ℝ n v x‖ ≤ ρ := rfl
example (k : Fin 3 → ℤ) : k1Norm k = ∑ i, |((k i : ℤ) : ℝ)| := rfl
example (w : R3 → ℝ) (r : ℝ) : X2NormLe w r =
    (Summable (fun k => (1 + k1Norm k) * k1Norm k * |sineCoeff w k|) ∧
      ∑' k, (1 + k1Norm k) * k1Norm k * |sineCoeff w k| ≤ r) := rfl
example (N : ℕ) (P : TCoeff N) (r₀ : ℝ) (v u : R3 → ℝ) : IsSmallSolT P r₀ v u =
    (ContDiffOn ℝ 2 u cubeQc ∧ (∀ x ∈ cubeQ, lapW u x + ∑ i, pdW i (tFlux P u i) x = 0) ∧
      (∀ x ∈ cubeQc \ cubeQ, u x = v x) ∧ X2NormLe (fun x => u x - v x) r₀) := rfl
example (N : ℕ) (ρ₀ r₀ δ : ℝ) (P P' : TCoeff N) : TNeumannClose ρ₀ r₀ δ P P' =
    ∀ v, IsHarmData v → C4Le v ρ₀ → ∃ u u', IsSmallSolT P r₀ v u ∧ IsSmallSolT P' r₀ v u' ∧
      faceSq (fun x => u x - u' x) ≤ δ ^ 2 := rfl
example (N : ℕ) (P P' : TCoeff (N + 1)) :
    a1L2Diff P P' = √(∑ i, ∑ j, ∫ x in cubeQ, (P 0 i j x - P' 0 i j x) ^ 2) := rfl
-- Reused from #1419 (QuadGradStability3D): the cube, derivatives, sine coefficients, faceSq.
example : cubeQ = Set.pi univ fun _ => Ioo 0 π := rfl
example : cubeQc = Set.pi univ fun _ => Icc 0 π := rfl
example (i : Fin 3) (f : R3 → ℝ) (x : R3) :
    pdW i f x = fderivWithin ℝ f cubeQc x (Pi.single i 1) := rfl
example (f : R3 → ℝ) (x : R3) : lapW f x = ∑ i, pdW i (pdW i f) x := rfl
example (w : R3 → ℝ) (k : Fin 3 → ℤ) :
    sineCoeff w k = (1 / π ^ 3) * ∫ x in cubeQ, w x * ∏ i, Real.sin (k i * x i) := rfl
example (f : R3 → ℝ) : faceSq f = ∑ i : Fin 3,
    ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), (pdW i f (Fin.insertNth i 0 y)) ^ 2) +
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), (pdW i f (Fin.insertNth i π y)) ^ 2) := rfl
