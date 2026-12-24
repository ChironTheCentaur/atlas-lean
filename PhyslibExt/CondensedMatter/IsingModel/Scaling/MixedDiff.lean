/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Mixed finite differences and local factorial bounds

Shared interface of the `SepAnalytic` rungs (pinned in the plan of the 3D Ising real-analyticity
line): the mixed difference `Δ_{h_1} ⋯ Δ_{h_m} f` and the hypothesis `MixedDiffFact f U` of local
factorial bounds `|Δ_{h_1} ⋯ Δ_{h_m} f (x)| ≤ A (B (m+1))^m ∏ ‖h_l‖` for small steps.

* `mdiff f h x`: the steps are peeled from the last one, `mdiff f h x =
  mdiff f (init h) (x + h last) - mdiff f (init h) x`;
* `mdiff_congr_ball`: `mdiff f h x` only reads `f` on `closedBall c R` when
  `dist x c + ∑ ‖h l‖ ≤ R`;
* `mdiff_snoc_eq`: the last step can be moved into the function, `mdiff f (snoc h v) =
  mdiff (Δ_v f) h`.

The consumer theorem `analyticOnNhd_of_mixedDiff` lives in `MixedDiffAnalytic`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.SepAnalytic

open Finset Metric

/-- The mixed finite difference `Δ_{h_1} ⋯ Δ_{h_m} f (x)`, peeling the last step first. -/
noncomputable def mdiff {E : Type*} [AddCommGroup E] (f : E → ℝ) : {m : ℕ} → (Fin m → E) → E → ℝ
  | 0, _, x => f x
  | m + 1, h, x => mdiff f (Fin.init h) (x + h (Fin.last m)) - mdiff f (Fin.init h) x

/-- local factorial mixed-difference bounds on U -/
def MixedDiffFact {E} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (U : Set E) : Prop :=
  ∀ x₀ ∈ U, ∃ r > 0, ∃ A B ρ : ℝ, 0 < ρ ∧ ∀ m : ℕ, ∀ h : Fin m → E, (∀ l, ‖h l‖ ≤ ρ / (m + 1)) →
    ∀ x ∈ Metric.ball x₀ r, |mdiff f h x| ≤ A * (B * (m + 1)) ^ m * ∏ l, ‖h l‖

section Algebra

variable {E : Type*} [AddCommGroup E]

@[simp] theorem mdiff_zero (f : E → ℝ) (h : Fin 0 → E) (x : E) : mdiff f h x = f x := rfl

theorem mdiff_succ (f : E → ℝ) {m : ℕ} (h : Fin (m + 1) → E) (x : E) :
    mdiff f h x = mdiff f (Fin.init h) (x + h (Fin.last m)) - mdiff f (Fin.init h) x := rfl

/-- `mdiff` is additive in the function. -/
theorem mdiff_sub (f g : E → ℝ) {m : ℕ} (h : Fin m → E) (x : E) :
    mdiff (fun y => f y - g y) h x = mdiff f h x - mdiff g h x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [mdiff_succ, ih]; ring

/-- `mdiff` commutes with translations. -/
theorem mdiff_comp_add (f : E → ℝ) (v : E) {m : ℕ} (h : Fin m → E) (x : E) :
    mdiff (fun y => f (y + v)) h x = mdiff f h (x + v) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [mdiff_succ, ih, add_right_comm]

/-- The last step moves into the function: `Δ_{h_1} ⋯ Δ_{h_m} Δ_v f = Δ_{h_1} ⋯ Δ_{h_m} (Δ_v f)`. -/
theorem mdiff_snoc_eq (f : E → ℝ) {m : ℕ} (h : Fin m → E) (v : E) (x : E) :
    mdiff f (Fin.snoc h v : Fin (m + 1) → E) x = mdiff (fun y => f (y + v) - f y) h x := by
  rw [mdiff_succ, mdiff_sub, mdiff_comp_add]
  simp [Fin.init_snoc, Fin.snoc_last]

end Algebra

section Normed

variable {E : Type*} [NormedAddCommGroup E]

/-- `mdiff f h x` only reads `f` on `closedBall c R` when `dist x c + ∑ ‖h l‖ ≤ R`. -/
theorem mdiff_congr_ball {f g : E → ℝ} {c : E} {R : ℝ} (hfg : ∀ y ∈ closedBall c R, f y = g y) :
    ∀ {m : ℕ} (h : Fin m → E) (x : E), dist x c + ∑ l, ‖h l‖ ≤ R → mdiff f h x = mdiff g h x
  | 0, h, x, hx => by
    simp only [mdiff_zero]
    exact hfg x (mem_closedBall.2 (by simpa using hx))
  | m + 1, h, x, hx => by
    rw [Fin.sum_univ_castSucc] at hx
    have hn : 0 ≤ ‖h (Fin.last m)‖ := norm_nonneg _
    have hs : 0 ≤ ∑ l : Fin m, ‖h (Fin.castSucc l)‖ := sum_nonneg fun _ _ => norm_nonneg _
    rw [mdiff_succ, mdiff_succ]
    congr 1
    · apply mdiff_congr_ball hfg
      have := dist_triangle (x + h (Fin.last m)) x c
      have h2 : dist (x + h (Fin.last m)) x = ‖h (Fin.last m)‖ := by simp [dist_eq_norm]
      simp only [Fin.init]
      linarith
    · apply mdiff_congr_ball hfg
      simp only [Fin.init]
      linarith

end Normed

end StatMech.Ising.Scaling.SepAnalytic
