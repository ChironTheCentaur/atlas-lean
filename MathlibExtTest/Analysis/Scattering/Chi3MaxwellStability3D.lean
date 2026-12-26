/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D`

Axiom guards for the proved lemmas, and `rfl` twins freezing `Chi3StabThmT` and every definition
it adds. Later rungs must prove exactly this statement.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D.polT_eq_zero_of_antisymm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polT_eq_zero_of_antisymm

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D.tSymm_kerrT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tSymm_kerrT

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D.polT_kerrT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polT_kerrT

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D.tClass_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tClass_zero

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D.exists_tClass_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tClass_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D.isSmallSolT_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSmallSolT_zero

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D.tDataClose_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tDataClose_zero

/-! ## Frozen statement (Theorem T) -/

example : Chi3StabThmT =
    ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ k : ℝ, 0 < k →
      (∃ m : ℤ, k ^ 2 = m + 1 / 2) →
      ∃ C : ℝ, 0 < C ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
          ∀ χ χ' : Tens4, TClass a M χ → TClass a M χ' →
          ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → TDataClose k ρ₀ r₀ δ χ χ' →
            √(∫ x in cubeQ, ∑ i, ∑ j, ∑ k, ∑ l, (χ x i j k l - χ' x i j k l) ^ 2) ≤
              C * Real.log (1 / δ) ^ (-4 : ℝ) := rfl

example : Tens4 = (R3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) := rfl
example (χ : Tens4) : TSymm χ = ∀ x i j k l, χ x i j k l = χ x i l k j := rfl
example (a M : ℝ) (χ : Tens4) :
    TClass a M χ = (TSymm χ ∧ ∀ i j k l, KClass a M (fun x => χ x i j k l)) := rfl
example (χ : Tens4) (x : R3) (E : Fin 3 → ℂ) : polT χ x E =
    fun i => ∑ j, ∑ k, ∑ l, (χ x i j k l : ℂ) * E j * (starRingEnd ℂ) (E k) * E l := rfl
example (χ : Tens4) (k r₀ : ℝ) (v u : VF) : IsSmallSolT χ k r₀ v u =
    (ContDiffOn ℝ 2 u cubeQc ∧
      (∀ x ∈ cubeQ, curlW (curlW u) x - ((k ^ 2 : ℝ) : ℂ) • u x + polT χ x (u x) = 0) ∧
      (∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → u x j = v x j) ∧
      W2PNormLe (fun x => u x - v x) r₀) := rfl
example (k ρ₀ r₀ δ : ℝ) (χ χ' : Tens4) : TDataClose k ρ₀ r₀ δ χ χ' =
    ∀ v, IsMaxData k v → C4LeV v ρ₀ → ∃ u u', IsSmallSolT χ k r₀ v u ∧
      IsSmallSolT χ' k r₀ v u' ∧ tanCurlSq (fun x => u x - u' x) ≤ δ ^ 2 := rfl
example (q : R3 → ℝ) : kerrT q = fun x i j k l =>
    q x * ((if i = j ∧ k = l then 1 else 0) + (if i = l ∧ k = j then 1 else 0)) / 2 := rfl
-- Reused unchanged from Theorem K's frozen file (their own twins freeze them there).
example : VF = (R3 → Fin 3 → ℂ) := rfl
example (z : Fin 3 → ℂ) : nsq z = ∑ i, ‖z i‖ ^ 2 := rfl
example (a M : ℝ) (q : R3 → ℝ) : KClass a M q = (ContDiff ℝ 4 q ∧ tsupport q ⊆ cubeK a ∧
    ∫ x, (lap q x) ^ 2 ≤ M ^ 2 ∧ (∀ j, ∫ x, (lap (pd j q) x) ^ 2 ≤ M ^ 2) ∧
      ∀ i j, ∫ x, (lap (pd i (pd j q)) x) ^ 2 ≤ M ^ 2) := rfl
example (k : ℝ) (v : VF) : IsMaxData k v =
    (ContDiff ℝ 4 v ∧ ∀ x, curlG (curlG v) x = ((k ^ 2 : ℝ) : ℂ) • v x) := rfl
example (v : VF) (ρ : ℝ) :
    C4LeV v ρ = ∀ x ∈ cubeQc, ∀ n ≤ 4, ‖iteratedFDeriv ℝ n v x‖ ≤ ρ := rfl
example (w : VF) (r : ℝ) : W2PNormLe w r =
    ((∀ j, Summable (fun n => (1 + n1Norm n) ^ 2 * ‖pecCoeff w j n‖)) ∧
      ∑ j, ∑' n, (1 + n1Norm n) ^ 2 * ‖pecCoeff w j n‖ ≤ r) := rfl
example (f : VF) : tanCurlSq f = ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
    ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖curlW f (Fin.insertNth i 0 y) j‖ ^ 2) +
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖curlW f (Fin.insertNth i π y) j‖ ^ 2) := rfl
example : cubeQ = Set.pi univ fun _ => Ioo 0 π := rfl
