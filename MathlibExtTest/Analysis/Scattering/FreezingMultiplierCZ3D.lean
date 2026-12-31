/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FreezingMultiplierCZ3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FreezingMultiplierCZ3D`
-/

open MeasureTheory Metric MathlibExt.Analysis.Scattering.FreezingMultiplierCZ3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The multiplier `1` keeps the bounds (with `Lm = 0`). -/
example {L A B : ℝ} (hB : 0 ≤ B) {f : E3 → ℝ} (hf : H1Ball L A B f) :
    H1Ball L (1 * A) (1 * B + 0 * A) (fun x => (fun _ => (1 : ℝ)) x * f x) :=
  h1Ball_mul hB zero_le_one le_rfl contDiff_const (fun _ _ => by simp)
    (fun _ _ => by simp) hf

/-- A constant coefficient has no freezing error: both bounds are `0`. -/
example {L κ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (b : E3) {K : (E3 → ℝ) → E3 → ℝ}
    (hK : ∀ u : E3 → ℝ, MemLp u 2 →
      H1Ball L (κ * √(∫ x, u x ^ 2)) (κ * √(∫ x, u x ^ 2)) (K u))
    {u : E3 → ℝ} (hu : MemLp u 2) :
    H1Ball L (0 * 1 * L * (κ * √(∫ x, u x ^ 2))) (0 * 1 * (L + 1) * (κ * √(∫ x, u x ^ 2)))
      (fun x => ((fun _ : E3 => (3 : ℝ)) (b + (1 : ℝ) • x) - (fun _ : E3 => (3 : ℝ)) b) * K u x) :=
  freezing_assembly hL zero_le_one le_rfl hκ contDiff_const b (fun _ _ => by simp) hK hu

/-- Control: the derivative term of the multiplier bound is needed. -/
example : ∀ A' : ℝ, ¬ H1Ball 1 A' (1 * 0) (fun x : E3 => x 0 * 1) :=
  (not_h1Ball_mul_without_derivative_term one_pos).2

/--
info: 'MathlibExt.Analysis.Scattering.FreezingMultiplierCZ3D.h1Ball_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h1Ball_mul

/--
info: 'MathlibExt.Analysis.Scattering.FreezingMultiplierCZ3D.freezing_assembly'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms freezing_assembly

/--
info: 'MathlibExt.Analysis.Scattering.FreezingMultiplierCZ3D.not_h1Ball_mul_without_derivative_term'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_h1Ball_mul_without_derivative_term

/-- Sums: two copies of an `H¹(B_L)` function. -/
example {L A B : ℝ} {f : E3 → ℝ} (hf : H1Ball L A B f) :
    H1Ball L (A + A) (B + B) (fun x => f x + f x) :=
  h1Ball_add hf hf

/--
info: 'MathlibExt.Analysis.Scattering.FreezingMultiplierCZ3D.freezing_assembly_entries'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms freezing_assembly_entries

/--
info: 'MathlibExt.Analysis.Scattering.FreezingMultiplierCZ3D.errRe_add_errIm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms errRe_add_errIm
