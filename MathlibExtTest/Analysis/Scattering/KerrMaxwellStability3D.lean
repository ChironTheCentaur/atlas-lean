/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KerrMaxwellStability3D`

Axiom guards for the non-vacuity results, and `rfl` twins freezing `KerrStabThmK` and every
definition it adds. Later rungs must prove exactly this statement.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.kClass_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kClass_zero

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.exists_kClass_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_kClass_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.isSmallSolK_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSmallSolK_zero

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.kDataClose_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kDataClose_zero

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.isMaxData_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isMaxData_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.exists_isMaxData_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isMaxData_ne_zero

/-! ## Frozen statement (Theorem K) -/

example : KerrStabThmK =
    ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ k : ℝ, 0 < k →
      (∃ m : ℤ, k ^ 2 = m + 1 / 2) →
      ∃ C : ℝ, 0 < C ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
          ∀ q q' : R3 → ℝ, KClass a M q → KClass a M q' →
          ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → KDataClose k ρ₀ r₀ δ q q' →
            √(∫ x in cubeQ, (q x - q' x) ^ 2) ≤ C * Real.log (1 / δ) ^ (-4 : ℝ) := rfl

example : VF = (R3 → Fin 3 → ℂ) := rfl
example (i : Fin 3) (f : R3 → ℂ) (x : R3) :
    pdWC i f x = fderivWithin ℝ f cubeQc x (Pi.single i 1) := rfl
example (j : Fin 3) (F : R3 → ℂ) (x : R3) :
    MathlibExt.Analysis.Scattering.QuadGradForward3D.pdC j F x =
      fderiv ℝ F x (Pi.single j 1) := rfl
example (E : VF) (x : R3) : curlW E x =
    ![pdWC 1 (fun y => E y 2) x - pdWC 2 (fun y => E y 1) x,
      pdWC 2 (fun y => E y 0) x - pdWC 0 (fun y => E y 2) x,
      pdWC 0 (fun y => E y 1) x - pdWC 1 (fun y => E y 0) x] := rfl
example (E : VF) (x : R3) : curlG E x =
    ![pdC 1 (fun y => E y 2) x - pdC 2 (fun y => E y 1) x,
      pdC 2 (fun y => E y 0) x - pdC 0 (fun y => E y 2) x,
      pdC 0 (fun y => E y 1) x - pdC 1 (fun y => E y 0) x] := rfl
example (z : Fin 3 → ℂ) : nsq z = ∑ i, ‖z i‖ ^ 2 := rfl
example (a M : ℝ) (q : R3 → ℝ) : KClass a M q = (ContDiff ℝ 4 q ∧ tsupport q ⊆ cubeK a ∧
    ∫ x, (lap q x) ^ 2 ≤ M ^ 2 ∧ (∀ j, ∫ x, (lap (pd j q) x) ^ 2 ≤ M ^ 2) ∧
      ∀ i j, ∫ x, (lap (pd i (pd j q)) x) ^ 2 ≤ M ^ 2) := rfl
example (k : ℝ) (v : VF) : IsMaxData k v =
    (ContDiff ℝ 4 v ∧ ∀ x, curlG (curlG v) x = ((k ^ 2 : ℝ) : ℂ) • v x) := rfl
example (v : VF) (ρ : ℝ) :
    C4LeV v ρ = ∀ x ∈ cubeQc, ∀ n ≤ 4, ‖iteratedFDeriv ℝ n v x‖ ≤ ρ := rfl
example (w : VF) (j : Fin 3) (n : Fin 3 → ℤ) : pecCoeff w j n =
    ((1 / π ^ 3 : ℝ) : ℂ) * ∫ x in cubeQ, w x j *
      ∏ i, (((if i = j then Real.cos (n i * x i) else Real.sin (n i * x i)) : ℝ) : ℂ) := rfl
example (n : Fin 3 → ℤ) : n1Norm n = ∑ i, |((n i : ℤ) : ℝ)| := rfl
example (w : VF) (r : ℝ) : W2PNormLe w r =
    ((∀ j, Summable (fun n => (1 + n1Norm n) ^ 2 * ‖pecCoeff w j n‖)) ∧
      ∑ j, ∑' n, (1 + n1Norm n) ^ 2 * ‖pecCoeff w j n‖ ≤ r) := rfl
example (q : R3 → ℝ) (k r₀ : ℝ) (v u : VF) : IsSmallSolK q k r₀ v u =
    (ContDiffOn ℝ 2 u cubeQc ∧
      (∀ x ∈ cubeQ,
        curlW (curlW u) x - ((k ^ 2 : ℝ) : ℂ) • u x + ((q x * nsq (u x) : ℝ) : ℂ) • u x = 0) ∧
      (∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → u x j = v x j) ∧
      W2PNormLe (fun x => u x - v x) r₀) := rfl
example (f : VF) : tanCurlSq f = ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
    ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖curlW f (Fin.insertNth i 0 y) j‖ ^ 2) +
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖curlW f (Fin.insertNth i π y) j‖ ^ 2) := rfl
example (k ρ₀ r₀ δ : ℝ) (q q' : R3 → ℝ) : KDataClose k ρ₀ r₀ δ q q' =
    ∀ v, IsMaxData k v → C4LeV v ρ₀ → ∃ u u', IsSmallSolK q k r₀ v u ∧
      IsSmallSolK q' k r₀ v u' ∧ tanCurlSq (fun x => u x - u' x) ≤ δ ^ 2 := rfl
-- Reused from #1419 (QuadGradStability3D): the cube and the real derivatives.
example : cubeQ = Set.pi univ fun _ => Ioo 0 π := rfl
example : cubeQc = Set.pi univ fun _ => Icc 0 π := rfl
example (a : ℝ) : cubeK a = Set.pi univ fun _ => Icc a (π - a) := rfl
example (i : Fin 3) (f : R3 → ℝ) (x : R3) : pd i f x = fderiv ℝ f x (Pi.single i 1) := rfl
example (f : R3 → ℝ) (x : R3) : lap f x = ∑ i, pd i (pd i f) x := rfl
