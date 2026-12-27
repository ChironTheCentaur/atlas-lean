/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KerrKUniform3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KerrKUniform3D`

Axiom guards for the k-uniform forward lemmas (rung R1 of `kerr-k`), and a check that `c_k ≤ 14`
at the smallest admissible wave number `k² = 1/2`.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.kGap_of_halfInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kGap_of_halfInt

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.exists_kFwdData_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_kFwdData_gap

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.exists_isSmallSolK_wiener_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSolK_wiener_gap

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.ck_le_fourteen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ck_le_fourteen

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.exists_isSmallSolK_C4_radius_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSolK_C4_radius_unif

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.exists_isSmallSolK_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSolK_unif

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.isSmallSolK_unique_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSmallSolK_unique_unif

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.existsUnique_smallSolK_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_smallSolK_unif

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.exists_sharp_size_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_sharp_size_unif

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.lemmaEK_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lemmaEK_unif

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.lemmaPK_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lemmaPK_unif

/-- `k² = 1/2` satisfies the gap condition. -/
example : KGap (Real.sqrt (1 / 2)) :=
  kGap_of_halfInt ⟨0, by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩

/-- At `k² = 1/2` the bound `c_k ≤ 14` is attained. -/
example : ck (Real.sqrt (1 / 2)) = 14 := by
  unfold ck
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- The quantifier order: the `ρ₁, E` of Lemma P_K do not depend on `k`. -/
example {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∃ E : ℝ, 0 ≤ E ∧
      ∀ k : ℝ, 0 < k → KGap k → ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ →
        ρ₀ ≤ r₁ → r₀ ≤ r₁ → ∀ q q' : R3 → ℝ, KClass a M q → KClass a M q' → ∀ δ : ℝ, 0 < δ →
        KDataClose k ρ₀ r₀ δ q q' → ∀ ε : ℝ, 0 < ε → ε ^ 5 = δ →
        ∀ Ea Eb Ec E0 : VF, IsMaxData k Ea → IsMaxData k Eb → IsMaxData k Ec →
          IsMaxData k E0 → ∀ m B : ℝ, C4LeV Ea m → C4LeV Eb m → C4LeV Ec m → C4LeV E0 B →
          3 * ε * m ≤ ρ₀ → 3 * ε * m ≤ ρ₁ →
          ‖IK q Ea Eb Ec E0 - IK q' Ea Eb Ec E0‖ ≤ ε ^ 2 * E * (1 + (3 * m) ^ 5) * B :=
  lemmaPK_unif ha ha2 M
