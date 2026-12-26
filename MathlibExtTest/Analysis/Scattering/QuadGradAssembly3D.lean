/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuadGradAssembly3D

/-!
# Tests for rung R7 (assembly): axiom guards, the frozen statement verbatim
-/

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open Set Real

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.freq_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms freq_bound

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.parseval_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parseval_split

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.norm_FQz_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_FQz_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.numeric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms numeric

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.final_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms final_diff

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.quadGradStabThmQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadGradStabThmQ


/-- The frozen statement, unfolded verbatim, is what is proved. -/
example : ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ →
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ P₁ P₂ : QGCoeff, QGClass a M P₁ → QGClass a M P₂ →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → QGDataClose ρ₀ r₀ δ P₁ P₂ →
        coeffL2Diff P₁ P₂ ≤ C * Real.log (1 / δ) ^ (-2 : ℝ) :=
  quadGradStabThmQ

/-- The class is not trivial: it holds a coefficient with `q ≠ 0`. -/
example (a M : ℝ) (ha : 0 < a) (ha' : a < π / 2) (hM : 0 < M) :
    ∃ P, QGClass a M P ∧ P.q ≠ fun _ => 0 := by
  exact exists_qgClass_q_ne_zero a M ha ha' hM
