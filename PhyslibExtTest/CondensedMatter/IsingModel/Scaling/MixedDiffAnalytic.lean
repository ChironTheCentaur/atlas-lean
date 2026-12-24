/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.MixedDiffAnalytic

/-! Tests for the `SepAnalytic` D-chain: values of `mdiff`, the pinned statement of
`analyticOnNhd_of_mixedDiff`, a non-vacuous instance of `MixedDiffFact` (constants), and the
`#print axioms` audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.MixedDiffAnalytic

open StatMech.Ising.Scaling.SepAnalytic

/-- `Δ_a Δ_b (y ↦ y²) = 2 a b`. -/
example (a b x : ℝ) : mdiff (fun y : ℝ => y ^ 2) ![a, b] x = 2 * a * b := by
  simp [mdiff_succ, Fin.init]
  ring

/-- `Δ_a f = f (· + a) - f`. -/
example (f : ℝ → ℝ) (a x : ℝ) : mdiff f ![a] x = f (x + a) - f x := by
  simp [mdiff_succ]

/-- A constant has vanishing differences of positive order. -/
theorem mdiff_const_succ (c : ℝ) {m : ℕ} (h : Fin (m + 1) → ℝ) (x : ℝ) :
    mdiff (fun _ : ℝ => c) h x = 0 := by
  rw [mdiff_succ, ← mdiff_comp_add, sub_self]

/-- `MixedDiffFact` is satisfiable: constants. -/
theorem mixedDiffFact_const (c : ℝ) : MixedDiffFact (fun _ : ℝ => c) Set.univ := by
  intro x₀ _
  refine ⟨1, one_pos, |c|, 1, 1, one_pos, fun m h _ x _ => ?_⟩
  cases m with
  | zero => simp
  | succ m =>
    rw [mdiff_const_succ, abs_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg c) (by positivity))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)

example (c : ℝ) : AnalyticOnNhd ℝ (fun _ : ℝ => c) Set.univ :=
  analyticOnNhd_of_mixedDiff isOpen_univ continuousOn_const (mixedDiffFact_const c)

/-- The pinned statement, verbatim. -/
example : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {U : Set E}, IsOpen U → ContinuousOn f U → MixedDiffFact f U →
    AnalyticOnNhd ℝ f U :=
  fun hU hf h => analyticOnNhd_of_mixedDiff hU hf h

/-- The pinned hypothesis, verbatim. -/
example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (U : Set E) :
    MixedDiffFact f U ↔
    ∀ x₀ ∈ U, ∃ r > 0, ∃ A B ρ : ℝ, 0 < ρ ∧ ∀ m : ℕ, ∀ h : Fin m → E,
      (∀ l, ‖h l‖ ≤ ρ / (m + 1)) →
      ∀ x ∈ Metric.ball x₀ r, |mdiff f h x| ≤ A * (B * (m + 1)) ^ m * ∏ l, ‖h l‖ :=
  Iff.rfl

/--
info: 'StatMech.Ising.Scaling.SepAnalytic.analyticOnNhd_of_mixedDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms analyticOnNhd_of_mixedDiff

/--
info: 'StatMech.Ising.Scaling.SepAnalytic.norm_iteratedFDeriv_le_of_mdiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_iteratedFDeriv_le_of_mdiff

/--
info: 'StatMech.Ising.Scaling.SepAnalytic.mdiff_convolution_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mdiff_convolution_bound

/--
info: 'StatMech.Ising.Scaling.SepAnalytic.hasSum_taylor_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasSum_taylor_of_bound

/--
info: 'StatMech.Ising.Scaling.SepAnalytic.analyticAt_of_tendsto_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms analyticAt_of_tendsto_smooth

/--
info: 'StatMech.Ising.Scaling.SepAnalytic.mdiff_congr_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mdiff_congr_ball

/--
info: 'StatMech.Ising.Scaling.SepAnalytic.pow_succ_pow_le_factorial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms pow_succ_pow_le_factorial

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.MixedDiffAnalytic
