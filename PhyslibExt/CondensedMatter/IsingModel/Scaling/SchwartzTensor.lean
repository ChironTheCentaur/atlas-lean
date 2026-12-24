/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Products of Schwartz Functions

`tensorS f`, for Schwartz functions `f 1, …, f k` on `E`, is the Schwartz function
`x ↦ ∏ i, f i (x i)` on `E^k`.
-/

@[expose] public section

namespace StatMech.SchwartzKernel

open SchwartzMap Finset
open scoped ContDiff

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma contDiff_comp_eval (f : 𝓢(E, ℝ)) (i : Fin k) : ContDiff ℝ ∞ fun x : Fin k → E => f (x i) :=
  (f.smooth _).comp 
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => E) i).contDiff

lemma norm_iteratedFDeriv_comp_eval_le (f : 𝓢(E, ℝ)) (i : Fin k) (n : ℕ) (x : Fin k → E) :
    ‖iteratedFDeriv ℝ n (fun x : Fin k → E => f (x i)) x‖ ≤ ‖iteratedFDeriv ℝ n f (x i)‖ := by
  let L : (Fin k → E) →L[ℝ] E := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => E) i
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact norm_le_pi_norm x i
  have h1 : iteratedFDeriv ℝ n (f ∘ L) x =
      (iteratedFDeriv ℝ n f (L x)).compContinuousLinearMap fun _ => L :=
    L.iteratedFDeriv_comp_right (f.smooth _) x (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ _
  rw [h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hL)

omit [NormedSpace ℝ E] in
lemma norm_pow_le_prod (x : Fin k → E) (p : ℕ) : ‖x‖ ^ p ≤ ∏ i, (1 + ‖x i‖) ^ p := by
  rw [prod_pow]
  have h1 : ∀ i, 1 ≤ 1 + ‖x i‖ := fun i => le_add_of_nonneg_right (norm_nonneg _)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ p
  refine (pi_norm_le_iff_of_nonneg (prod_nonneg fun i _ => by positivity)).mpr fun i => ?_
  rw [← mul_prod_erase univ _ (mem_univ i)]
  have h2 : 1 ≤ ∏ j ∈ univ.erase i, (1 + ‖x j‖) := by
    refine prod_induction _ (fun t : ℝ => 1 ≤ t) (fun a b => one_le_mul_of_one_le_of_one_le) le_rfl
      fun j _ => h1 j
  nlinarith [norm_nonneg (x i)]

/-- The product `x ↦ ∏ i, f i (x i)` of Schwartz functions. -/
noncomputable def tensorS (f : Fin k → 𝓢(E, ℝ)) : 𝓢(Fin k → E, ℝ) where
  toFun x := ∏ i, f i (x i)
  smooth' := contDiff_prod fun i _ => contDiff_comp_eval (f i) i
  decay' p n := by
    classical
    let C : Fin k → ℝ := fun i =>
      2 ^ p * ((Finset.Iic (p, n)).sup fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) (f i)
    have hC : ∀ i, ∀ m ≤ n, ∀ y, (1 + ‖y‖) ^ p * ‖iteratedFDeriv ℝ m (f i) y‖ ≤ C i :=
      fun i m hm y => one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (p, n)) le_rfl hm (f i) y
    refine ⟨∑ q ∈ (univ : Finset (Fin k)).sym n,
      ((q : Multiset (Fin k)).countPerms : ℝ) * ∏ i, C i, fun x => ?_⟩
    have h1 := norm_iteratedFDeriv_prod_le (𝕜 := ℝ) (u := (univ : Finset (Fin k)))
      (f := fun i (x : Fin k → E) => f i (x i)) (N := ∞)
      (fun i _ => contDiff_comp_eval (f i) i) (x := x) (n := n) (by exact_mod_cast le_top)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun q _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_right (norm_pow_le_prod x p)
      (prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    refine le_trans (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_comp_eval_le (f i) i _ x)
      (by positivity)) (hC i _ ?_ (x i))
    exact (Multiset.count_le_card _ _).trans_eq q.2

lemma tensorS_apply (f : Fin k → 𝓢(E, ℝ)) (x : Fin k → E) : tensorS f x = ∏ i, f i (x i) := rfl

end StatMech.SchwartzKernel
