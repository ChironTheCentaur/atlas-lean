/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Derivatives of a Function Times a Polynomial Weight

On `(ℝ^d)^k` let `bracket x i = 1 + |x i|²` for the `i`-th point. If the derivatives of `f` at `x`
of order at most `n` are bounded by `B`, then those of `(∏ i, bracket x i ^ N) f` are bounded by
`(1 + d (‖x‖ + n)²)^(N k) B` (`norm_iteratedFDeriv_weight_mul_le`). The bound is a `k`-th power,
which is what the growth of the `k`-point functions needs.
-/

@[expose] public section

namespace StatMech.SchwartzKernel

open Finset
open scoped ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of `f` at `x` of order at most `n` are bounded by `B`. -/
def DerivLE (n : ℕ) (x : E) (B : ℝ) (f : E → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ B

lemma DerivLE.add {n : ℕ} {x : E} {A B : ℝ} {f g : E → ℝ} (hf : DerivLE n x A f)
    (hg : DerivLE n x B g) : DerivLE n x (A + B) fun y => f y + g y := by
  refine ⟨hf.1.add hg.1, fun i hi => ?_⟩
  have h1 : ContDiff ℝ i f := hf.1.of_le (by exact_mod_cast le_top)
  have h2 : ContDiff ℝ i g := hg.1.of_le (by exact_mod_cast le_top)
  have : iteratedFDeriv ℝ i (fun y => f y + g y) x = _ :=
    iteratedFDeriv_add_apply h1.contDiffAt h2.contDiffAt
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 i hi) (hg.2 i hi))

lemma DerivLE.sum {n : ℕ} {x : E} {ι : Type*} (s : Finset ι) {A : ι → ℝ} {f : ι → E → ℝ}
    (hf : ∀ j, DerivLE n x (A j) (f j)) :
    DerivLE n x (∑ j ∈ s, A j) fun y => ∑ j ∈ s, f j y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    refine ⟨contDiff_const, fun i _ => ?_⟩
    have : iteratedFDeriv ℝ i (fun _ : E => (0 : ℝ)) = 0 := iteratedFDeriv_fun_zero
    rw [this]; simp
  | insert j s hj ih =>
    simp only [sum_insert hj]
    exact (hf j).add ih

/-- Multiplication by a coordinate. -/
lemma DerivLE.clm_mul {n : ℕ} {x : E} {B : ℝ} {f : E → ℝ} (hf : DerivLE n x B f)
    {L : E →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) : DerivLE n x ((‖x‖ + n) * B) fun y => L y * f y := by
  refine ⟨L.contDiff.mul hf.1, fun i hi => ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf.2 0 (Nat.zero_le _))
  have h0 : ‖iteratedFDeriv ℝ 0 (⇑L) x‖ ≤ ‖x‖ := by
    rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  have hfd : fderiv ℝ (⇑L) = fun _ => L := funext fun _ => L.fderiv
  have h1 : ‖iteratedFDeriv ℝ 1 (⇑L) x‖ ≤ 1 := by
    rw [← zero_add 1, ← norm_iteratedFDeriv_fderiv, hfd, norm_iteratedFDeriv_zero]
    exact hL
  have h2 : ∀ j, ‖iteratedFDeriv ℝ (j + 2) (⇑L) x‖ = 0 := fun j => by
    rw [show j + 2 = (j + 1) + 1 by ring, ← norm_iteratedFDeriv_fderiv, hfd,
      iteratedFDeriv_succ_const]
    simp
  refine (norm_iteratedFDeriv_mul_le (N := ∞) L.contDiff hf.1 x
    (by exact_mod_cast le_top)).trans ?_
  rcases i with _ | i
  · simp only [zero_add, sum_range_one, Nat.choose_self, Nat.cast_one, one_mul]
    refine mul_le_mul (h0.trans ?_) (hf.2 0 (Nat.zero_le _)) (norm_nonneg _) (by positivity)
    exact le_add_of_nonneg_right n.cast_nonneg
  · rw [sum_range_succ', sum_range_succ']
    have hz : ∑ j ∈ range i, ((i + 1).choose (j + 1 + 1) : ℝ) *
        ‖iteratedFDeriv ℝ (j + 1 + 1) (⇑L) x‖ * ‖iteratedFDeriv ℝ (i + 1 - (j + 1 + 1)) f x‖ = 0 :=
      sum_eq_zero fun j _ => by rw [h2 j]; ring
    rw [hz, zero_add]
    simp only [zero_add, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, one_mul]
    have h3 := hf.2 (i + 1 - 1) ((Nat.sub_le _ _).trans hi)
    have h4 := hf.2 (i + 1 - 0) hi
    have h5 : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    calc _ ≤ ((i + 1 : ℕ) : ℝ) * 1 * B + ‖x‖ * B := by gcongr
      _ ≤ (‖x‖ + n) * B := by nlinarith

/-- Multiplication by `1 + ∑ L_a²`. -/
lemma DerivLE.sq_mul {n : ℕ} {x : E} {B : ℝ} {f : E → ℝ} (hf : DerivLE n x B f) {d : ℕ}
    {L : Fin d → E →L[ℝ] ℝ} (hL : ∀ a, ‖L a‖ ≤ 1) :
    DerivLE n x ((1 + d * (‖x‖ + n) ^ 2) * B) fun y => (1 + ∑ a, L a y ^ 2) * f y := by
  have h1 := hf.add (DerivLE.sum univ fun a => (hf.clm_mul (hL a)).clm_mul (hL a))
  convert h1 using 1
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · funext y
    rw [add_mul, one_mul, sum_mul]
    exact congrArg _ (sum_congr rfl fun a _ => by ring)

end General

variable {k d : ℕ}

/-- The weight `1 + |x i|²` of the `i`-th point. -/
def bracket (x : Fin k → Fin d → ℝ) (i : Fin k) : ℝ := 1 + ∑ a, x i a ^ 2

lemma one_le_bracket (x : Fin k → Fin d → ℝ) (i : Fin k) : 1 ≤ bracket x i :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

lemma bracket_le (x : Fin k → Fin d → ℝ) (i : Fin k) : bracket x i ≤ 1 + d * ‖x‖ ^ 2 := by
  have : ∑ a, x i a ^ 2 ≤ ∑ _a : Fin d, ‖x‖ ^ 2 := sum_le_sum fun a _ => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (x i) a).trans (norm_le_pi_norm x i)) 2
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact add_le_add_right this 1

/-- The coordinate `x ↦ x i a`. -/
def coord (i : Fin k) (a : Fin d) : (Fin k → Fin d → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Fin d → ℝ) i)

lemma coord_apply (i : Fin k) (a : Fin d) (x : Fin k → Fin d → ℝ) : coord i a x = x i a := rfl

lemma norm_coord_le (i : Fin k) (a : Fin d) : ‖coord i a‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact (norm_le_pi_norm (x i) a).trans (norm_le_pi_norm x i)

/-- **Derivatives of a weighted function.** -/
theorem DerivLE.weight_mul {n : ℕ} {x : Fin k → Fin d → ℝ} {B : ℝ} {f : (Fin k → Fin d → ℝ) → ℝ}
    (hf : DerivLE n x B f) (N : ℕ) :
    DerivLE n x ((1 + d * (‖x‖ + n) ^ 2) ^ (N * k) * B)
      fun y => (∏ i, bracket y i ^ N) * f y := by
  classical
  have h1 : ∀ (i : Fin k) (N : ℕ) {B : ℝ} {f : (Fin k → Fin d → ℝ) → ℝ}, DerivLE n x B f →
      DerivLE n x ((1 + d * (‖x‖ + n) ^ 2) ^ N * B) fun y => bracket y i ^ N * f y := by
    intro i N
    induction N with
    | zero => intro B f hf; simpa using hf
    | succ N ih =>
      intro B f hf
      have := (ih hf).sq_mul (L := fun a => coord i a) fun a => norm_coord_le i a
      convert this using 1
      · ring
      · funext y
        change _ = bracket y i * _
        ring
  have h2 : ∀ s : Finset (Fin k), DerivLE n x ((1 + d * (‖x‖ + n) ^ 2) ^ (N * s.card) * B)
      fun y => (∏ i ∈ s, bracket y i ^ N) * f y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hf
    | insert j s hj ih =>
      convert h1 j N ih using 1
      · rw [card_insert_of_notMem hj]; ring
      · funext y
        rw [prod_insert hj]; ring
  simpa using h2 univ

end StatMech.SchwartzKernel
