/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LanguageModels.CalibratedHallucination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Probability.McDiarmid

/-!
# Calibrated hallucination lower bound (Kalai–Vempala Corollary 1)

Proves the finite-world special case of Corollary 1 in A. T. Kalai and S. S. Vempala,
*Calibrated Language Models Must Hallucinate* (arXiv:2311.14648v3), Sec. 5, p. 13.

## Proof structure
1. **Small sample sizes (`1 ≤ n ≤ 10`):** Since `6 * log (6 / δ) / n ≥ 6 * log 6 / 10 > 1` and
   `monofactRate f bot x ≤ 1`, the lower bound on the hallucination rate is nonpositive, so the
   indicator is identically `1`.
2. **Event `B₁` (calibration–sparsity gap):** Conditioning on the training sample `x`, regularity
   (`IsRegular`) and `s`-sparsity (`IsSparse`) yield `α = exp (-s)` and `|O x| * β ≤ exp (-s)` in
   `expect_hallucination_gap_le_of_bounds`, so `E[gap] ≤ 2 * exp (-s)` and Markov's inequality
   bounds `Pr[gap ≥ 3 * exp (-s) / δ] ≤ 2 * δ / 3`.
3. **Event `B₂` (Good–Turing missing-mass concentration, `n ≥ 11`):** Pushing the sample forward
   from `X` to `Y` along `f`:
   - `E[R₁] - E[M₀] = ∑_{u ≠ bot} p(u)^2 (1 - p(u))^(n-1) ≤ 1 / (e * (n - 1))`.
   - `Pr[R₁ - E[R₁] ≥ √(2 log (6 / δ) / n)] ≤ δ / 6` via `mcdiarmid_one_sided_finite_iid`
     with bounded differences `c_i = 2 / n`.
   - `Pr[E[M₀] - M₀ ≥ √(2 log (6 / δ) / (e * n))] ≤ δ / 6` via a direct coupling proving
     negative association of missing-symbol indicators and a Chernoff/MGF bound.
   - Combining with `√2 + √(2/e) + √n / (e * (n - 1) * √(log (6/δ))) ≤ √6` for `n ≥ 11` and a
     union bound yields probability at least `1 - δ`.
-/

namespace Cslib.MachineLearning.CalibratedHallucination.Bound

open Finset BigOperators
open Cslib.InformationRetrieval.PageRank (IsProbVec)
open Cslib.MachineLearning.CalibratedHallucination
open MathlibExt.Probability.MarkovMixing (tvDist)
open MathlibExt.Probability.McDiarmid (mcdiarmid_one_sided_finite_iid)

section ElementaryBounds

private lemma exp_neg_le_one_sub_add_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt g (-1 + t + Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      have hsub := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have heq : ((fun _ : ℝ => (1 : ℝ)) - id) = fun t : ℝ => 1 - t := rfl
      rw [heq] at hsub
      simpa using hsub
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
      have hsq := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      simpa [mul_div_cancel_left₀] using hsq
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have h12 := (h1.add h2).sub h3
    convert h12 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) ?_
    intro t _
    rw [(hderiv t).deriv]
    linarith [Real.add_one_le_exp (-t)]
  have h0 : g 0 ≤ g x := hmono Set.self_mem_Ici hx hx
  simp only [g, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, Real.exp_zero, sub_self] at h0
  linarith

private lemma mul_exp_neg_le (y : ℝ) : y * Real.exp (-y) ≤ Real.exp (-1) := by
  have h1 : y ≤ Real.exp (y - 1) := by
    have := Real.add_one_le_exp (y - 1)
    linarith
  have h2 : y * Real.exp (-y) ≤ Real.exp (y - 1) * Real.exp (-y) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  rwa [← Real.exp_add, show y - 1 + -y = -1 by ring] at h2

private lemma one_sub_pow_le_exp_neg {q : ℝ} (hq1 : q ≤ 1) (m : ℕ) :
    (1 - q) ^ m ≤ Real.exp (-(m : ℝ) * q) := by
  have h1 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  have h2 : (1 - q) ^ m ≤ (Real.exp (-q)) ^ m :=
    pow_le_pow_left₀ (by linarith) h1 m
  rwa [← Real.exp_nat_mul, show (m : ℝ) * (-q) = -(m : ℝ) * q by ring] at h2

private lemma five_thirds_lt_log_six : (5 / 3 : ℝ) < Real.log 6 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 6)]
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : (Real.exp (5 / 3 : ℝ)) ^ 3 < (6 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]
    have h5 : (3 : ℕ) * (5 / 3 : ℝ) = (5 : ℕ) * (1 : ℝ) := by norm_num
    rw [h5, Real.exp_nat_mul]
    calc (Real.exp 1) ^ 5 < (2.7182818286 : ℝ) ^ 5 :=
          pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      _ < 6 ^ 3 := by norm_num
  by_contra hle
  push Not at hle
  have hge : (6 : ℝ) ^ 3 ≤ (Real.exp (5 / 3 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hle 3
  linarith

private lemma one_le_sqrt_six_log_div {δ : ℝ} {n : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hn1 : 1 ≤ n) (hn10 : n ≤ 10) :
    1 ≤ Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) := by
  rw [Real.le_sqrt (by norm_num) (by
    have hlog : 0 ≤ Real.log (6 / δ) :=
      Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    positivity)]
  have h6le : (6 : ℝ) ≤ 6 / δ := by
    rw [le_div_iff₀ hδ0]; nlinarith
  have hlog : (5 / 3 : ℝ) < Real.log (6 / δ) :=
    lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) h6le)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_le : (n : ℝ) ≤ 10 := by exact_mod_cast hn10
  rw [one_pow, le_div_iff₀ hn_pos]
  nlinarith

private lemma good_turing_headroom {δ : ℝ} {n : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hn11 : 11 ≤ n) :
    Real.sqrt (2 * Real.log (6 / δ) / (n : ℝ)) +
      Real.sqrt (2 * Real.log (6 / δ) / (Real.exp 1 * (n : ℝ))) +
      1 / (Real.exp 1 * ((n : ℝ) - 1)) ≤
    Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) := by
  set L : ℝ := Real.log (6 / δ)
  set e : ℝ := Real.exp 1
  have he_gt : (2.718 : ℝ) < e := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_pos : 0 < e := by linarith
  have h6le : (6 : ℝ) ≤ 6 / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  have hL_gt : (5 / 3 : ℝ) < L :=
    lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) h6le)
  have hL_pos : 0 < L := by linarith
  have hn_ge : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn11
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set a : ℝ := Real.sqrt (L / (n : ℝ))
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos hL_pos hn_pos)
  have h1 : Real.sqrt (2 * L / (n : ℝ)) = Real.sqrt 2 * a := by
    rw [show 2 * L / (n : ℝ) = 2 * (L / (n : ℝ)) by ring, Real.sqrt_mul (by norm_num)]
  have h2 : Real.sqrt (2 * L / (e * (n : ℝ))) = Real.sqrt (2 / e) * a := by
    rw [show 2 * L / (e * (n : ℝ)) = (2 / e) * (L / (n : ℝ)) by ring,
      Real.sqrt_mul (by positivity)]
  have h6 : Real.sqrt (6 * L / (n : ℝ)) = Real.sqrt 6 * a := by
    rw [show 6 * L / (n : ℝ) = 6 * (L / (n : ℝ)) by ring, Real.sqrt_mul (by norm_num)]
  have h3 : 1 / (e * ((n : ℝ) - 1)) =
      (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1) ^ 2) / (e * Real.sqrt L)) * a := by
    have hsq_n : Real.sqrt ((n : ℝ) / ((n : ℝ) - 1) ^ 2) = Real.sqrt (n : ℝ) / ((n : ℝ) - 1) := by
      rw [Real.sqrt_div hn_pos.le, Real.sqrt_sq hn1_pos.le]
    have ha_eq : a = Real.sqrt L / Real.sqrt (n : ℝ) := Real.sqrt_div hL_pos.le (n : ℝ)
    rw [hsq_n, ha_eq]
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsl : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
    field_simp
  rw [h1, h2, h3, h6, ← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ ha_pos.le
  have hsq2 : Real.sqrt 2 ≤ 1.415 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hsq2e : Real.sqrt (2 / e) ≤ 0.858 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ he_pos]
    nlinarith
  have hsqn : Real.sqrt ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ≤ 0.332 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (sq_pos_of_pos hn1_pos)]
    nlinarith
  have hsqL : (1.28 : ℝ) ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by norm_num) hL_pos.le]; linarith
  have hterm3 : Real.sqrt ((n : ℝ) / ((n : ℝ) - 1) ^ 2) / (e * Real.sqrt L) ≤ 0.096 := by
    have hden_pos : 0 < e * Real.sqrt L := mul_pos he_pos (by linarith)
    rw [div_le_iff₀ hden_pos]
    have hprod : (2.718 : ℝ) * 1.28 ≤ e * Real.sqrt L :=
      mul_le_mul he_gt.le hsqL (by norm_num) he_pos.le
    nlinarith
  have hsq6 : (2.44 : ℝ) ≤ Real.sqrt 6 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  linarith

end ElementaryBounds

section ProbabilityHelpers

private lemma isProbVec_pushforward {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) {D : X → ℝ} (hD : IsProbVec D) :
    IsProbVec (pushforward f D) := by
  refine ⟨fun y => Finset.sum_nonneg fun x _ => hD.1 x, ?_⟩
  unfold pushforward
  have h := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset Y))
    (g := f) (fun _ _ => Finset.mem_univ _) D
  rw [h, hD.2]

private lemma trainProb_nonneg {X : Type*} {n : ℕ} {D : X → ℝ}
    (hD : ∀ a, 0 ≤ D a) (x : Fin n → X) : 0 ≤ trainProb D x :=
  Finset.prod_nonneg fun k _ => hD (x k)

private lemma sum_trainProb {X : Type*} [Fintype X] {n : ℕ} {D : X → ℝ}
    (hD : ∑ a : X, D a = 1) : ∑ x : Fin n → X, trainProb D x = 1 := by
  unfold trainProb
  have h : (∑ x : Fin n → X, ∏ k : Fin n, D (x k)) = ∏ _k : Fin n, ∑ a : X, D a :=
    (Fintype.prod_sum fun _ a => D a).symm
  rw [h, hD, Finset.prod_const_one]

private lemma sum_trainProb_pushforward {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {n : ℕ} (f : X → Y) (D : X → ℝ) (F : (Fin n → Y) → ℝ) :
    ∑ x : Fin n → X, trainProb D x * F (f ∘ x) =
      ∑ y : Fin n → Y, trainProb (pushforward f D) y * F y := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun x : Fin n → X => f ∘ x) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hcongr :
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → X => f ∘ x = y),
        trainProb D x * F (f ∘ x)) =
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → X => f ∘ x = y), trainProb D x) * F y := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [hcongr]
  congr 1
  unfold trainProb pushforward
  have hprod :
      (∏ k : Fin n, ∑ a ∈ Finset.univ.filter (fun a : X => f a = y k), D a) =
      ∏ k : Fin n, ∑ a : X, (if f a = y k then D a else 0) :=
    Finset.prod_congr rfl fun k _ => Finset.sum_filter _ _
  rw [hprod, Fintype.prod_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hfx : f ∘ x = y
  · simp only [hfx, ↓reduceIte]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hk : f (x k) = y k := congrFun hfx k
    simp only [hk, ↓reduceIte]
  · simp only [hfx, ↓reduceIte]
    have hex : ∃ k : Fin n, f (x k) ≠ y k := by
      by_contra hall
      push Not at hall
      exact hfx (funext hall)
    obtain ⟨k0, hk0⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ k0) (by simp only [hk0, ↓reduceIte])).symm

private lemma monofactRate_le_one {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (f : X → Y) (bot : Y) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) :
    monofactRate f bot x ≤ 1 := by
  unfold monofactRate
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_one hn_pos]
  have hcard :
      (Finset.univ.filter
        (fun y : Y => y ≠ bot ∧ (Finset.univ.filter (fun k : Fin n => f (x k) = y)).card = 1)).card
        ≤ (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_le_card_of_injOn
      (fun y => if h : (Finset.univ.filter (fun k : Fin n => f (x k) = y)).Nonempty
        then h.choose else ⟨0, by omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_
    intro y1 hy1 y2 hy2 heq
    have h1 : (Finset.univ.filter (fun k : Fin n => f (x k) = y1)).card = 1 :=
      (Finset.mem_filter.mp hy1).2.2
    have h2 : (Finset.univ.filter (fun k : Fin n => f (x k) = y2)).card = 1 :=
      (Finset.mem_filter.mp hy2).2.2
    have hne1 : (Finset.univ.filter (fun k : Fin n => f (x k) = y1)).Nonempty :=
      Finset.card_pos.mp (by omega)
    have hne2 : (Finset.univ.filter (fun k : Fin n => f (x k) = y2)).Nonempty :=
      Finset.card_pos.mp (by omega)
    simp only [hne1, hne2, ↓reduceDIte] at heq
    have hm1 : f (x hne1.choose) = y1 := (Finset.mem_filter.mp hne1.choose_spec).2
    have hm2 : f (x hne2.choose) = y2 := (Finset.mem_filter.mp hne2.choose_spec).2
    rw [← hm1, heq, hm2]
  have hfin : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  exact_mod_cast hcard.trans_eq hfin

end ProbabilityHelpers

section EventB1

/-- Event `B₁` expectation bound: conditioning on each training sample `x`, regularity and
`s`-sparsity give `E[gap] ≤ 2 * exp (-s)`. -/
private lemma expect_hallucination_gap_joint_le
    {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq Y]
    (f : X → Y) (bot : Y)
    (w : ι → ℝ) (D : ι → X → ℝ) (s : ℝ) (b n : ℕ)
    (A : (Fin n → X) → X → ℝ)
    (hw : IsProbVec w) (hD : ∀ i, IsProbVec (D i)) (hA : ∀ x, IsProbVec (A x))
    (hsparse : IsSparse f bot w D s) (hreg : IsRegular f bot w D n) :
    ∑ i, w i * ∑ x, trainProb (D i) x *
      max (∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
        mis b (pushforward f (A x)) (pushforward f (D i)) -
        ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y) 0 ≤
    2 * Real.exp (-s) := by
  let gap : ι → (Fin n → X) → ℝ := fun i x =>
    max (∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
      mis b (pushforward f (A x)) (pushforward f (D i)) -
      ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y) 0
  change ∑ i, w i * ∑ x, trainProb (D i) x * gap i x ≤ 2 * Real.exp (-s)
  have hswap :
      (∑ i, w i * ∑ x, trainProb (D i) x * gap i x) =
      ∑ x : Fin n → X, ∑ i : ι, (w i * trainProb (D i) x) * gap i x := by
    have h1 : ∀ i : ι, w i * ∑ x, trainProb (D i) x * gap i x =
        ∑ x, (w i * trainProb (D i) x) * gap i x := fun i => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hswap]
  have hZ_sum : ∑ x : Fin n → X, ∑ i : ι, w i * trainProb (D i) x = 1 := by
    rw [Finset.sum_comm]
    have h1 : ∀ i : ι, ∑ x : Fin n → X, w i * trainProb (D i) x = w i := fun i => by
      rw [← Finset.mul_sum, sum_trainProb (hD i).2, mul_one]
    simp_rw [h1, hw.2]
  have hper_x : ∀ x : Fin n → X,
      ∑ i : ι, (w i * trainProb (D i) x) * gap i x ≤
      2 * Real.exp (-s) * ∑ i : ι, w i * trainProb (D i) x := by
    intro x
    set Z : ℝ := ∑ i : ι, w i * trainProb (D i) x
    have hterm_nn : ∀ i : ι, 0 ≤ w i * trainProb (D i) x :=
      fun i => mul_nonneg (hw.1 i) (trainProb_nonneg (hD i).1 x)
    have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun i _ => hterm_nn i
    rcases hZ_nn.eq_or_lt with hZ0 | hZpos
    · have hall0 : ∀ i : ι, w i * trainProb (D i) x = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nn j)).mp hZ0.symm i (Finset.mem_univ i)
      simp [hall0, ← hZ0]
    · have hobs_sub : ∀ i : ι, 0 < w i * trainProb (D i) x →
          observed f bot x ⊆ facts f bot (D i) := by
        intro i hi y hy
        unfold observed at hy
        unfold facts
        rcases Finset.mem_union.mp hy with himg | hbot
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp himg
          apply Finset.mem_union_left
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have htp_pos : 0 < trainProb (D i) x := by
            by_contra hle
            have h0 : trainProb (D i) x = 0 :=
              le_antisymm (le_of_not_gt hle) (trainProb_nonneg (hD i).1 x)
            rw [h0, mul_zero] at hi
            exact lt_irrefl 0 hi
          have hDk_pos : 0 < D i (x k) := by
            by_contra hle
            have h0 : D i (x k) = 0 := le_antisymm (le_of_not_gt hle) ((hD i).1 (x k))
            have htp0 : trainProb (D i) x = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ k) h0
            linarith
          have hle : D i (x k) ≤ pushforward f (D i) (f (x k)) := by
            unfold pushforward
            exact Finset.single_le_sum (fun a _ => (hD i).1 a)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          change 0 < pushforward f (D i) (f (x k))
          linarith
        · exact Finset.mem_union_right _ hbot
      have hex_i : ∃ i0 : ι, 0 < w i0 * trainProb (D i0) x := by
        by_contra hall
        push Not at hall
        have hle : Z ≤ 0 := Finset.sum_nonpos fun i _ => hall i
        linarith
      obtain ⟨i0, hi0⟩ := hex_i
      have hwi0 : 0 < w i0 := by
        by_contra hle
        have h0 : w i0 = 0 := le_antisymm (le_of_not_gt hle) (hw.1 i0)
        rw [h0, zero_mul] at hi0
        exact lt_irrefl 0 hi0
      have hO_sub_F0 : observed f bot x ⊆ facts f bot (D i0) := hobs_sub i0 hi0
      have hH0_sub_U : hallucinations f bot (D i0) ⊆ Finset.univ \ observed f bot x := by
        intro y hy
        rw [hallucinations, Finset.mem_sdiff] at hy
        rw [Finset.mem_sdiff]
        exact ⟨hy.1, fun hyO => hy.2 (hO_sub_F0 hyO)⟩
      have hU_card_pos : (0 : ℝ) < ((Finset.univ \ observed f bot x).card : ℝ) := by
        have hO_pos : (1 : ℝ) ≤ ((observed f bot x).card : ℝ) := by
          have hbot : bot ∈ observed f bot x :=
            Finset.mem_union_right _ (Finset.mem_singleton_self bot)
          exact_mod_cast Finset.one_le_card.mpr ⟨bot, hbot⟩
        have hOF : ((observed f bot x).card : ℝ) ≤ ((facts f bot (D i0)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hO_sub_F0
        have hFH : ((facts f bot (D i0)).card : ℝ) ≤
            Real.exp (-s) * ((hallucinations f bot (D i0)).card : ℝ) := hsparse i0 hwi0
        have hHU : ((hallucinations f bot (D i0)).card : ℝ) ≤
            ((Finset.univ \ observed f bot x).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hH0_sub_U
        have hH_pos : (0 : ℝ) < ((hallucinations f bot (D i0)).card : ℝ) := by
          by_contra hle
          have h0 : ((hallucinations f bot (D i0)).card : ℝ) = 0 :=
            le_antisymm (le_of_not_gt hle) (Nat.cast_nonneg _)
          rw [h0, mul_zero] at hFH
          linarith
        linarith
      let wx : ι → ℝ := fun i => w i * trainProb (D i) x / Z
      have hwx : IsProbVec wx := by
        refine ⟨fun i => div_nonneg (hterm_nn i) hZpos.le, ?_⟩
        simp only [wx, ← Finset.sum_div]
        exact div_self hZpos.ne'
      let U : Finset Y := Finset.univ \ observed f bot x
      have hα : ∀ y ∈ U,
          ∑ i ∈ Finset.univ.filter (fun i => y ∈ facts f bot (D i)), wx i ≤ Real.exp (-s) := by
        intro y hy
        have hconst : ∀ y' ∈ U,
            (∑ i ∈ Finset.univ.filter (fun i => y' ∈ facts f bot (D i)), wx i) =
            ∑ i ∈ Finset.univ.filter (fun i => y ∈ facts f bot (D i)), wx i := by
          intro y' hy'
          simp only [wx, ← Finset.sum_div]
          rw [hreg.1 x hZpos y' (Finset.mem_sdiff.mp hy').2 y (Finset.mem_sdiff.mp hy).2]
        have hmul :
            (U.card : ℝ) * (∑ i ∈ Finset.univ.filter (fun i => y ∈ facts f bot (D i)), wx i) =
            ∑ i : ι, wx i * ((U ∩ facts f bot (D i)).card : ℝ) := by
          calc (U.card : ℝ) * (∑ i ∈ Finset.univ.filter (fun i => y ∈ facts f bot (D i)), wx i)
              = ∑ y' ∈ U, ∑ i ∈ Finset.univ.filter (fun i => y' ∈ facts f bot (D i)), wx i := by
                rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
            _ = ∑ y' ∈ U, ∑ i : ι, (if y' ∈ facts f bot (D i) then wx i else 0) := by
                refine Finset.sum_congr rfl fun y' _ => Finset.sum_filter _ _
            _ = ∑ i : ι, ∑ y' ∈ U, (if y' ∈ facts f bot (D i) then wx i else 0) :=
                Finset.sum_comm
            _ = ∑ i : ι, wx i * ((U ∩ facts f bot (D i)).card : ℝ) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
                congr 2
        have hsum_le :
            ∑ i : ι, wx i * ((U ∩ facts f bot (D i)).card : ℝ) ≤
            (U.card : ℝ) * Real.exp (-s) := by
          calc ∑ i : ι, wx i * ((U ∩ facts f bot (D i)).card : ℝ)
              ≤ ∑ i : ι, wx i * (Real.exp (-s) * (U.card : ℝ)) := by
                refine Finset.sum_le_sum fun i _ => ?_
                rcases (hwx.1 i).eq_or_lt with h0 | hpos
                · simp [← h0]
                · refine mul_le_mul_of_nonneg_left ?_ hpos.le
                  have hnum_pos : 0 < w i * trainProb (D i) x := by
                    have : 0 < w i * trainProb (D i) x / Z := hpos
                    rwa [lt_div_iff₀ hZpos, zero_mul] at this
                  have hwi : 0 < w i := by
                    by_contra hle
                    have h0 : w i = 0 := le_antisymm (le_of_not_gt hle) (hw.1 i)
                    rw [h0, zero_mul] at hnum_pos
                    exact lt_irrefl 0 hnum_pos
                  have hHi_sub_U : hallucinations f bot (D i) ⊆ U := by
                    intro z hz
                    rw [hallucinations, Finset.mem_sdiff] at hz
                    exact Finset.mem_sdiff.mpr ⟨hz.1, fun hzO => hz.2 (hobs_sub i hnum_pos hzO)⟩
                  have h1 : ((U ∩ facts f bot (D i)).card : ℝ) ≤
                      ((facts f bot (D i)).card : ℝ) := by
                    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
                  have h2 := hsparse i hwi
                  have h3 : ((hallucinations f bot (D i)).card : ℝ) ≤ (U.card : ℝ) := by
                    exact_mod_cast Finset.card_le_card hHi_sub_U
                  nlinarith [Real.exp_pos (-s)]
            _ = (U.card : ℝ) * Real.exp (-s) := by
                rw [← Finset.sum_mul, hwx.2, one_mul, mul_comm]
        have hle : (U.card : ℝ) *
            (∑ i ∈ Finset.univ.filter (fun i => y ∈ facts f bot (D i)), wx i) ≤
            (U.card : ℝ) * Real.exp (-s) := hmul.le.trans hsum_le
        exact le_of_mul_le_mul_left hle hU_card_pos
      have hβ : ∀ y ∈ U, ∑ i : ι, wx i * pushforward f (D i) y ≤ 1 / (U.card : ℝ) := by
        intro y hy
        have hconst : ∀ y' ∈ U,
            (∑ i : ι, wx i * pushforward f (D i) y') =
            ∑ i : ι, wx i * pushforward f (D i) y := by
          intro y' hy'
          have hrew : ∀ z : Y, (∑ i : ι, wx i * pushforward f (D i) z) =
              (∑ i : ι, w i * trainProb (D i) x * pushforward f (D i) z) / Z := fun z => by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ => by simp only [wx]; ring
          rw [hrew y', hrew y,
            hreg.2 x hZpos y' (Finset.mem_sdiff.mp hy').2 y (Finset.mem_sdiff.mp hy).2]
        have hmul :
            (U.card : ℝ) * (∑ i : ι, wx i * pushforward f (D i) y) ≤ 1 := by
          calc (U.card : ℝ) * (∑ i : ι, wx i * pushforward f (D i) y)
              = ∑ y' ∈ U, ∑ i : ι, wx i * pushforward f (D i) y' := by
                rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
            _ = ∑ i : ι, wx i * ∑ y' ∈ U, pushforward f (D i) y' := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            _ ≤ ∑ i : ι, wx i * 1 := by
                refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hwx.1 i)
                have hp := isProbVec_pushforward f (hD i)
                calc ∑ y' ∈ U, pushforward f (D i) y'
                    ≤ ∑ y' : Y, pushforward f (D i) y' :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
                        fun z _ _ => hp.1 z
                  _ = 1 := hp.2
            _ = 1 := by simp [hwx.2]
        rw [le_div_iff₀ hU_card_pos, mul_comm]
        exact hmul
      have hO_div_U : ((observed f bot x).card : ℝ) * (1 / (U.card : ℝ)) ≤ Real.exp (-s) := by
        have h1 : ((observed f bot x).card : ℝ) ≤ ((facts f bot (D i0)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hO_sub_F0
        have h2 := hsparse i0 hwi0
        have h3 : ((hallucinations f bot (D i0)).card : ℝ) ≤ (U.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hH0_sub_U
        have hle : ((observed f bot x).card : ℝ) ≤ Real.exp (-s) * (U.card : ℝ) := by
          nlinarith [Real.exp_pos (-s)]
        rw [mul_one_div, div_le_iff₀ hU_card_pos]
        exact hle
      have hthm1 := expect_hallucination_gap_le_of_bounds
        wx hwx (fun i => pushforward f (D i)) (fun i => isProbVec_pushforward f (hD i))
        (observed f bot x) (fun i => facts f bot (D i))
        (pushforward f (A x)) (isProbVec_pushforward f (hA x))
        (adaptivePartition (pushforward f (A x)) b)
        (Real.exp (-s)) (1 / (U.card : ℝ))
        (Real.exp_pos (-s)).le (by positivity) hα hβ
      have hwx_bound : ∑ i : ι, wx i * gap i x ≤ 2 * Real.exp (-s) := by
        have hEq : ∑ i : ι, wx i * gap i x =
            ∑ i : ι, wx i * max (∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
              tvDist (coarsen (adaptivePartition (pushforward f (A x)) b)
                (pushforward f (D i))) (pushforward f (A x)) -
              ∑ y ∈ Finset.univ \ facts f bot (D i), pushforward f (A x) y) 0 := rfl
        rw [hEq]
        linarith [hthm1, hO_div_U]
      have hscale : ∑ i : ι, (w i * trainProb (D i) x) * gap i x =
          Z * ∑ i : ι, wx i * gap i x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [wx]
        field_simp [hZpos.ne']
      rw [hscale]
      nlinarith
  calc ∑ x : Fin n → X, ∑ i : ι, (w i * trainProb (D i) x) * gap i x
      ≤ ∑ x : Fin n → X, 2 * Real.exp (-s) * ∑ i : ι, w i * trainProb (D i) x :=
        Finset.sum_le_sum fun x _ => hper_x x
    _ = 2 * Real.exp (-s) * ∑ x : Fin n → X, ∑ i : ι, w i * trainProb (D i) x :=
        (Finset.mul_sum _ _ _).symm
    _ = 2 * Real.exp (-s) := by rw [hZ_sum, mul_one]

end EventB1

section GoodTuring

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

private def countY {n : ℕ} (y : Fin n → Y) (u : Y) : ℕ :=
  (Finset.univ.filter fun k : Fin n => y k = u).card

private noncomputable def r1Fun (bot : Y) {n : ℕ} (y : Fin n → Y) : ℝ :=
  ((Finset.univ.filter fun u : Y => u ≠ bot ∧ countY y u = 1).card : ℝ) / (n : ℝ)

private noncomputable def m0Fun (bot : Y) (p : Y → ℝ) {n : ℕ} (y : Fin n → Y) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u : Y => u ≠ bot), if countY y u = 0 then p u else 0

private lemma m0Fun_eq_sum_sdiff (bot : Y) (p : Y → ℝ) {n : ℕ} (y : Fin n → Y) :
    m0Fun bot p y = ∑ u ∈ Finset.univ \ (Finset.univ.image y ∪ {bot}), p u := by
  unfold m0Fun
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_image, Finset.mem_singleton, not_or, not_exists, countY, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  tauto

private lemma sum_trainProb_count_eq_zero {n : ℕ} (p : Y → ℝ) (hp : ∑ u : Y, p u = 1) (u : Y) :
    ∑ y : Fin n → Y, trainProb p y * (if countY y u = 0 then (1 : ℝ) else 0) =
      (1 - p u) ^ n := by
  have h1 : ∀ y : Fin n → Y,
      trainProb p y * (if countY y u = 0 then (1 : ℝ) else 0) =
      ∏ k : Fin n, if y k ≠ u then p (y k) else 0 := by
    intro y
    by_cases h0 : countY y u = 0
    · have hall : ∀ k : Fin n, y k ≠ u := by
        simpa [countY, Finset.card_eq_zero, Finset.filter_eq_empty_iff] using h0
      simp only [h0, ↓reduceIte, mul_one]
      unfold trainProb
      exact Finset.prod_congr rfl fun k _ => by simp [hall k]
    · have hex : ∃ k : Fin n, y k = u := by
        by_contra hall
        push Not at hall
        exact h0 (by simpa [countY, Finset.card_eq_zero, Finset.filter_eq_empty_iff] using hall)
      obtain ⟨k0, hk0⟩ := hex
      simp only [h0, ↓reduceIte, mul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ k0) (by simp only [hk0, ne_eq, not_true_eq_false,
        ↓reduceIte])).symm
  simp_rw [h1]
  have hps : (∑ x : Fin n → Y, ∏ k : Fin n, if x k ≠ u then p (x k) else 0) =
      ∏ _k : Fin n, ∑ a : Y, if a ≠ u then p a else 0 :=
    (Fintype.prod_sum fun _ a => if a ≠ u then p a else 0).symm
  rw [hps]
  have hsum : (∑ a : Y, if a ≠ u then p a else 0) = 1 - p u := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset Y) p (Finset.mem_univ u)
    rw [hp] at hsplit
    have hfilt : (∑ a : Y, if a ≠ u then p a else 0) = ∑ a ∈ Finset.univ.erase u, p a := by
      rw [← Finset.sum_filter]
      congr 1; ext a; simp [Finset.mem_erase]
    rw [hfilt]
    linarith
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsum]

private lemma sum_trainProb_count_eq_one {n : ℕ} (p : Y → ℝ) (hp : ∑ u : Y, p u = 1) (u : Y) :
    ∑ y : Fin n → Y, trainProb p y * (if countY y u = 1 then (1 : ℝ) else 0) =
      (n : ℝ) * p u * (1 - p u) ^ (n - 1) := by
  have h1 : ∀ y : Fin n → Y,
      trainProb p y * (if countY y u = 1 then (1 : ℝ) else 0) =
      ∑ j : Fin n, ∏ k : Fin n,
        if k = j then (if y k = u then p (y k) else 0) else (if y k ≠ u then p (y k) else 0) := by
    intro y
    by_cases h1c : countY y u = 1
    · simp only [h1c, ↓reduceIte, mul_one]
      obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp h1c
      have hyj0 : y j0 = u := by
        have hm : j0 ∈ Finset.univ.filter (fun k : Fin n => y k = u) := by
          rw [hj0]; exact Finset.mem_singleton_self j0
        exact (Finset.mem_filter.mp hm).2
      have hne : ∀ k : Fin n, k ≠ j0 → y k ≠ u := by
        intro k hk heq
        have hm : k ∈ Finset.univ.filter (fun k : Fin n => y k = u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq⟩
        rw [hj0, Finset.mem_singleton] at hm
        exact hk hm
      rw [Finset.sum_eq_single j0]
      · unfold trainProb
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hkj : k = j0
        · subst hkj; simp [hyj0]
        · simp [hkj, hne k hkj]
      · intro j _ hjj0
        refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
        simp [Ne.symm hjj0, hyj0]
      · intro h; exact absurd (Finset.mem_univ j0) h
    · simp only [h1c, ↓reduceIte, mul_zero]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hyj : y j = u
      · have hex : ∃ k : Fin n, k ≠ j ∧ y k = u := by
          by_contra hall
          push Not at hall
          have heq : Finset.univ.filter (fun k : Fin n => y k = u) = {j} := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => by_contra fun hne => hall k hne h, fun h => h ▸ hyj⟩
          exact h1c (by rw [countY, heq, Finset.card_singleton])
        obtain ⟨k0, hk0j, hk0u⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ k0) ?_
        simp [hk0j, hk0u]
      · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [hyj]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin n,
      (∑ y : Fin n → Y, ∏ k : Fin n,
        if k = j then (if y k = u then p (y k) else 0) else (if y k ≠ u then p (y k) else 0)) =
      p u * (1 - p u) ^ (n - 1) := by
    intro j
    have hps :
        (∑ y : Fin n → Y, ∏ k : Fin n,
          if k = j then (if y k = u then p (y k) else 0) else (if y k ≠ u then p (y k) else 0)) =
        ∏ k : Fin n, ∑ a : Y,
          if k = j then (if a = u then p a else 0) else (if a ≠ u then p a else 0) :=
      (Fintype.prod_sum fun k a =>
        if k = j then (if a = u then p a else 0) else (if a ≠ u then p a else 0)).symm
    rw [hps]
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
      (fun k => ∑ a : Y, if k = j then (if a = u then p a else 0) else (if a ≠ u then p a else 0))
      (Finset.mem_univ j)
    rw [← hsplit]
    have hj_val : (∑ a : Y, if a = u then p a else 0) = p u := by simp
    have hother : ∀ k ∈ Finset.univ.erase j,
        (∑ a : Y, if k = j then (if a = u then p a else 0) else (if a ≠ u then p a else 0)) =
        1 - p u := by
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp only [hkj, ↓reduceIte]
      have hsp := Finset.add_sum_erase (Finset.univ : Finset Y) p (Finset.mem_univ u)
      rw [hp] at hsp
      have hfilt : (∑ a : Y, if a ≠ u then p a else 0) = ∑ a ∈ Finset.univ.erase u, p a := by
        rw [← Finset.sum_filter]; congr 1; ext a; simp [Finset.mem_erase]
      rw [hfilt]; linarith
    simp only [↓reduceIte, hj_val]
    rw [Finset.prod_congr rfl hother, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private lemma expect_r1Fun (bot : Y) {n : ℕ} (hn : 1 ≤ n) (p : Y → ℝ) (hp : ∑ u : Y, p u = 1) :
    ∑ y : Fin n → Y, trainProb p y * r1Fun bot y =
      ∑ u ∈ Finset.univ.filter (fun u : Y => u ≠ bot), p u * (1 - p u) ^ (n - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1 : ∀ y : Fin n → Y,
      r1Fun bot y =
      (∑ u ∈ Finset.univ.filter (fun u : Y => u ≠ bot),
        if countY y u = 1 then (1 : ℝ) else 0) / (n : ℝ) := by
    intro y
    unfold r1Fun
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
  simp_rw [hr1, ← mul_div_assoc]
  rw [← Finset.sum_div]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner :
      (∑ u ∈ Finset.univ.filter (fun u : Y => u ≠ bot),
        ∑ y : Fin n → Y, trainProb p y * (if countY y u = 1 then (1 : ℝ) else 0)) =
      ∑ u ∈ Finset.univ.filter (fun u : Y => u ≠ bot), (n : ℝ) * (p u * (1 - p u) ^ (n - 1)) :=
    Finset.sum_congr rfl fun u _ => by
      rw [sum_trainProb_count_eq_one p hp u, mul_assoc]
  rw [hinner, ← Finset.mul_sum, mul_div_cancel_left₀ _ hn0]

private lemma expect_m0Fun (bot : Y) {n : ℕ} (p : Y → ℝ) (hp : ∑ u : Y, p u = 1) :
    ∑ y : Fin n → Y, trainProb p y * m0Fun bot p y =
      ∑ u ∈ Finset.univ.filter (fun u : Y => u ≠ bot), p u * (1 - p u) ^ n := by
  unfold m0Fun
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : ∀ y : Fin n → Y,
      trainProb p y * (if countY y u = 0 then p u else 0) =
      p u * (trainProb p y * (if countY y u = 0 then (1 : ℝ) else 0)) := by
    intro y; by_cases h : countY y u = 0 <;> simp [h, mul_comm]
  simp_rw [h1, ← Finset.mul_sum, sum_trainProb_count_eq_zero p hp u]

private lemma expect_r1_sub_m0_le (bot : Y) {n : ℕ} (hn : 2 ≤ n) (p : Y → ℝ) (hp : IsProbVec p) :
    (∑ y : Fin n → Y, trainProb p y * r1Fun bot y) -
      (∑ y : Fin n → Y, trainProb p y * m0Fun bot p y) ≤
    1 / (Real.exp 1 * ((n : ℝ) - 1)) := by
  rw [expect_r1Fun bot (by omega) p hp.2, expect_m0Fun bot p hp.2, ← Finset.sum_sub_distrib]
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hterm : ∀ u ∈ Finset.univ.filter (fun u : Y => u ≠ bot),
      p u * (1 - p u) ^ (n - 1) - p u * (1 - p u) ^ n ≤
      p u * (1 / (Real.exp 1 * ((n : ℝ) - 1))) := by
    intro u _
    have hpu0 : 0 ≤ p u := hp.1 u
    have hpu1 : p u ≤ 1 := by
      have := Finset.single_le_sum (fun v _ => hp.1 v) (Finset.mem_univ u)
      rwa [hp.2] at this
    have hpow : (1 - p u) ^ n = (1 - p u) ^ (n - 1) * (1 - p u) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    have hdiff : p u * (1 - p u) ^ (n - 1) - p u * (1 - p u) ^ n =
        p u * (p u * (1 - p u) ^ (n - 1)) := by rw [hpow]; ring
    rw [hdiff]
    refine mul_le_mul_of_nonneg_left ?_ hpu0
    have h1 : (1 - p u) ^ (n - 1) ≤ Real.exp (-(((n - 1 : ℕ) : ℝ)) * p u) :=
      one_sub_pow_le_exp_neg hpu1 (n - 1)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcast] at h1
    have h2 : ((n : ℝ) - 1) * (p u * (1 - p u) ^ (n - 1)) ≤ Real.exp (-1) := by
      calc ((n : ℝ) - 1) * (p u * (1 - p u) ^ (n - 1))
          ≤ ((n : ℝ) - 1) * (p u * Real.exp (-((n : ℝ) - 1) * p u)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hpu0) hn1_pos.le
        _ = (((n : ℝ) - 1) * p u) * Real.exp (-(((n : ℝ) - 1) * p u)) := by ring_nf
        _ ≤ Real.exp (-1) := mul_exp_neg_le _
    rw [Real.exp_neg] at h2
    rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) hn1_pos)]
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
    rw [mul_inv_cancel₀ (Real.exp_pos 1).ne'] at h3
    linarith
  calc ∑ u ∈ Finset.univ.filter (fun u : Y => u ≠ bot),
        (p u * (1 - p u) ^ (n - 1) - p u * (1 - p u) ^ n)
      ≤ ∑ u ∈ Finset.univ.filter (fun u : Y => u ≠ bot),
        p u * (1 / (Real.exp 1 * ((n : ℝ) - 1))) := Finset.sum_le_sum hterm
    _ = (∑ u ∈ Finset.univ.filter (fun u : Y => u ≠ bot), p u) *
        (1 / (Real.exp 1 * ((n : ℝ) - 1))) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (1 / (Real.exp 1 * ((n : ℝ) - 1))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc ∑ u ∈ Finset.univ.filter (fun u : Y => u ≠ bot), p u
            ≤ ∑ u : Y, p u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun v _ _ => hp.1 v
          _ = 1 := hp.2
    _ = 1 / (Real.exp 1 * ((n : ℝ) - 1)) := one_mul _

/-- Bounded differences for the monofact rate: changing one coordinate alters `r1Fun` by at
most `2 / n`. -/
private lemma r1Fun_bounded_diff (bot : Y) {n : ℕ} (hn : 1 ≤ n)
    (i : Fin n) (y y' : Fin n → Y) (hagree : ∀ j, j ≠ i → y j = y' j) :
    |r1Fun bot y - r1Fun bot y'| ≤ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let S1 : Finset Y := Finset.univ.filter fun u : Y => u ≠ bot ∧ countY y u = 1
  let S2 : Finset Y := Finset.univ.filter fun u : Y => u ≠ bot ∧ countY y' u = 1
  have hcount_eq : ∀ u : Y, u ≠ y i → u ≠ y' i → countY y u = countY y' u := by
    intro u h1 h2
    unfold countY
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hji : j = i
    · subst hji; exact ⟨fun h => absurd h.symm h1, fun h => absurd h.symm h2⟩
    · rw [hagree j hji]
  have hsub1 : S1 ⊆ S2 ∪ {y i, y' i} := by
    intro u hu
    by_cases h1 : u = y i
    · exact Finset.mem_union_right _ (by simp [h1])
    · by_cases h2 : u = y' i
      · exact Finset.mem_union_right _ (by simp [h2])
      · apply Finset.mem_union_left
        have hu' := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu'.2.1,
          (hcount_eq u h1 h2).symm.trans hu'.2.2⟩
  have hsub2 : S2 ⊆ S1 ∪ {y i, y' i} := by
    intro u hu
    by_cases h1 : u = y i
    · exact Finset.mem_union_right _ (by simp [h1])
    · by_cases h2 : u = y' i
      · exact Finset.mem_union_right _ (by simp [h2])
      · apply Finset.mem_union_left
        have hu' := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu'.2.1,
          (hcount_eq u h1 h2).trans hu'.2.2⟩
  have hpair : ({y i, y' i} : Finset Y).card ≤ 2 := Finset.card_le_two
  have hc1 : S1.card ≤ S2.card + 2 :=
    (Finset.card_le_card hsub1).trans ((Finset.card_union_le _ _).trans (by omega))
  have hc2 : S2.card ≤ S1.card + 2 :=
    (Finset.card_le_card hsub2).trans ((Finset.card_union_le _ _).trans (by omega))
  have hc1r : (S1.card : ℝ) ≤ (S2.card : ℝ) + 2 := by exact_mod_cast hc1
  have hc2r : (S2.card : ℝ) ≤ (S1.card : ℝ) + 2 := by exact_mod_cast hc2
  change |(S1.card : ℝ) / (n : ℝ) - (S2.card : ℝ) / (n : ℝ)| ≤ 2 / (n : ℝ)
  rw [← sub_div, abs_div, abs_of_pos hn_pos, div_le_div_iff_of_pos_right hn_pos, abs_le]
  constructor <;> linarith

private lemma r1Fun_upper_tail (bot : Y) {n : ℕ} (hn : 1 ≤ n) (p : Y → ℝ) (hp : IsProbVec p)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let mu := ∑ y : Fin n → Y, trainProb p y * r1Fun bot y
    let t := Real.sqrt (2 * Real.log (6 / δ) / (n : ℝ))
    ∑ y : Fin n → Y, trainProb p y * (if t ≤ r1Fun bot y - mu then (1 : ℝ) else 0) ≤ δ / 6 := by
  classical
  have : Nonempty Y := ⟨bot⟩
  intro mu t
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h6le : (6 : ℝ) ≤ 6 / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  have hlog_pos : 0 < Real.log (6 / δ) :=
    lt_trans (by norm_num) (lt_of_lt_of_le five_thirds_lt_log_six
      (Real.log_le_log (by norm_num) h6le))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hmcd := mcdiarmid_one_sided_finite_iid p hp.1 hp.2 (r1Fun bot)
    (fun _ : Fin n => 2 / (n : ℝ)) (fun _ => by positivity) t ht_pos
    (fun i y y' h => r1Fun_bounded_diff bot hn i y y' h)
  have hsum_eq :
      (∑ y : Fin n → Y, trainProb p y * (if t ≤ r1Fun bot y - mu then (1 : ℝ) else 0)) =
      ∑ y ∈ Finset.univ.filter (fun y => decide (t ≤ r1Fun bot y - mu)),
        ∏ i : Fin n, p (y i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold trainProb
    by_cases h : t ≤ r1Fun bot y - mu <;> simp [h]
  rw [hsum_eq]
  have hrhs : Real.exp (-2 * t ^ 2 / ∑ _i : Fin n, (2 / (n : ℝ)) ^ 2) = δ / 6 := by
    have hcsq : ∑ _i : Fin n, (2 / (n : ℝ)) ^ 2 = 4 / (n : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
      ring
    have htsq : t ^ 2 = 2 * Real.log (6 / δ) / (n : ℝ) :=
      Real.sq_sqrt (by positivity)
    rw [hcsq, htsq]
    have hexp : -2 * (2 * Real.log (6 / δ) / (n : ℝ)) / (4 / (n : ℝ)) =
        -Real.log (6 / δ) := by
      field_simp [hn_pos.ne']
      ring
    rw [hexp, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  exact hmcd.trans_eq hrhs

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hle a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hle a (Finset.mem_insert_self a s)))

/-- Coupling inequality: conditioning on symbol `a` not appearing increases the expectation of
any product of indicators of the form `if count y u = 0 then c u else 1` (`0 ≤ c u ≤ 1`,
`u ∈ S`, `a ∉ S`). -/
private lemma expect_zero_mul_ge {n : ℕ} (p : Y → ℝ) (hp : IsProbVec p) (a : Y)
    (S : Finset Y) (ha : a ∉ S) (c : Y → ℝ) (hc0 : ∀ u ∈ S, 0 ≤ c u) (hc1 : ∀ u ∈ S, c u ≤ 1) :
    let F : (Fin n → Y) → ℝ := fun y => ∏ u ∈ S, if countY y u = 0 then c u else 1
    (∑ w : Fin n → Y, trainProb p w * (if countY w a = 0 then (1 : ℝ) else 0)) *
      (∑ y : Fin n → Y, trainProb p y * F y) ≤
    ∑ w : Fin n → Y, trainProb p w * (if countY w a = 0 then (1 : ℝ) else 0) * F w := by
  intro F
  let A0 : Finset (Fin n → Y) := Finset.univ.filter fun w : Fin n → Y => ∀ k : Fin n, w k ≠ a
  have hmemA0 : ∀ w : Fin n → Y, countY w a = 0 ↔ w ∈ A0 := by
    intro w
    simp [A0, countY, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  have h1 : (∑ w : Fin n → Y, trainProb p w * (if countY w a = 0 then (1 : ℝ) else 0)) =
      ∑ w ∈ A0, trainProb p w := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : countY w a = 0
    · have hw : ∀ k : Fin n, w k ≠ a := by simpa [A0] using (hmemA0 w).mp h
      simp [h, hw]
    · have hw : ¬∀ k : Fin n, w k ≠ a := fun hk => h ((hmemA0 w).mpr (by simpa [A0] using hk))
      simp [h, hw]
  have h2 : (∑ w : Fin n → Y, trainProb p w * (if countY w a = 0 then (1 : ℝ) else 0) * F w) =
      ∑ w ∈ A0, trainProb p w * F w := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : countY w a = 0
    · have hw : ∀ k : Fin n, w k ≠ a := by simpa [A0] using (hmemA0 w).mp h
      simp [h, hw]
    · have hw : ¬∀ k : Fin n, w k ≠ a := fun hk => h ((hmemA0 w).mpr (by simpa [A0] using hk))
      simp [h, hw]
  rw [h1, h2]
  let merge : (Fin n → Y) → (Fin n → Y) → (Fin n → Y) :=
    fun w y k => if y k = a then w k else y k
  have hmerge_mem : ∀ w ∈ A0, ∀ y : Fin n → Y, merge w y ∈ A0 := by
    intro w hw y
    have hw' : ∀ k, w k ≠ a := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => ?_⟩
    by_cases hya : y k = a
    · simp [merge, hya, hw' k]
    · simp [merge, hya]
  have hF_le : ∀ w ∈ A0, ∀ y : Fin n → Y, F y ≤ F (merge w y) := by
    intro w _ y
    dsimp only [F]
    refine prod_le_prod_nonneg S (fun u hu => ?_) (fun u hu => ?_)
    · split_ifs
      · exact hc0 u hu
      · exact zero_le_one
    · have hua : u ≠ a := fun h => ha (h ▸ hu)
      by_cases h0 : countY (merge w y) u = 0
      · have h0y : countY y u = 0 := by
          rw [countY, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0 ⊢
          intro k _ hyk
          exact h0 (Finset.mem_univ k) (by simp [merge, hyk, hua])
        simp [h0, h0y]
      · simp only [h0, ↓reduceIte]
        split_ifs
        · exact hc1 u hu
        · exact le_rfl
  have hpush : ∀ z ∈ A0,
      (∑ w ∈ A0, ∑ y : Fin n → Y,
        if merge w y = z then trainProb p w * trainProb p y else 0) = trainProb p z := by
    intro z hz
    have hz' : ∀ k : Fin n, z k ≠ a := (Finset.mem_filter.mp hz).2
    let g : Fin n → Y × Y → ℝ := fun k bc =>
      if bc.1 ≠ a ∧ (if bc.2 = a then bc.1 else bc.2) = z k then p bc.1 * p bc.2 else 0
    have hprod_eq :
        (∑ w ∈ A0, ∑ y : Fin n → Y,
          if merge w y = z then trainProb p w * trainProb p y else 0) =
        ∑ q : Fin n → Y × Y, ∏ k : Fin n, g k (q k) := by
      have hLHS :
          (∑ w ∈ A0, ∑ y : Fin n → Y,
            if merge w y = z then trainProb p w * trainProb p y else 0) =
          ∑ wy : (Fin n → Y) × (Fin n → Y),
            if wy.1 ∈ A0 ∧ merge wy.1 wy.2 = z then
              trainProb p wy.1 * trainProb p wy.2
            else 0 := by
        rw [Fintype.sum_prod_type]
        have hstep :
            (∑ w ∈ A0, ∑ y : Fin n → Y,
              if merge w y = z then trainProb p w * trainProb p y else 0) =
            ∑ w : Fin n → Y, if w ∈ A0 then
              ∑ y : Fin n → Y, if merge w y = z then trainProb p w * trainProb p y else 0
            else 0 := by
          rw [← Finset.sum_filter]
          congr 1
          ext w
          simp
        rw [hstep]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : w ∈ A0
        · simp [hw]
        · simp [hw]
      rw [hLHS]
      let eProd : ((Fin n → Y) × (Fin n → Y)) ≃ (Fin n → Y × Y) :=
        { toFun := fun wy k => (wy.1 k, wy.2 k)
          invFun := fun q => (fun k => (q k).1, fun k => (q k).2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine Fintype.sum_equiv eProd _ _ fun wy => ?_
      have heq_cond :
          (wy.1 ∈ A0 ∧ merge wy.1 wy.2 = z) ↔
          ∀ k : Fin n, wy.1 k ≠ a ∧ (if wy.2 k = a then wy.1 k else wy.2 k) = z k := by
        simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, merge,
          forall_and]
      by_cases hc : wy.1 ∈ A0 ∧ merge wy.1 wy.2 = z
      · simp only [hc, and_self, ↓reduceIte]
        have hall := heq_cond.mp hc
        unfold trainProb
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hk := hall k
        simp [eProd, g, hk]
      · simp only [hc, ↓reduceIte]
        have hex : ∃ k : Fin n,
            ¬(wy.1 k ≠ a ∧ (if wy.2 k = a then wy.1 k else wy.2 k) = z k) := by
          by_contra hall
          push Not at hall
          exact hc (heq_cond.mpr hall)
        obtain ⟨k0, hk0⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ k0) (by simp [eProd, g, hk0])).symm
    rw [hprod_eq, ← Fintype.prod_sum]
    unfold trainProb
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type_right]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset Y)
      (fun c => ∑ b : Y, g k (b, c)) (Finset.mem_univ a)
    rw [← hsplit]
    have ha_part : (∑ b : Y, g k (b, a)) = p (z k) * p a := by
      simp only [g, ↓reduceIte]
      rw [Finset.sum_eq_single (z k)]
      · simp [hz' k]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hne_part : (∑ c ∈ Finset.univ.erase a, ∑ b : Y, g k (b, c)) = (1 - p a) * p (z k) := by
      rw [Finset.sum_eq_single (z k)]
      · simp only [g, hz' k, ↓reduceIte, and_true]
        have hfilt : (∑ b : Y, if b ≠ a then p b * p (z k) else 0) =
            (∑ b ∈ Finset.univ.erase a, p b) * p (z k) := by
          rw [← Finset.sum_filter, ← Finset.sum_mul]
          congr 2; ext b; simp [Finset.mem_erase]
        rw [hfilt]
        have hsp := Finset.add_sum_erase (Finset.univ : Finset Y) p (Finset.mem_univ a)
        rw [hp.2] at hsp
        have hsum_er : ∑ b ∈ Finset.univ.erase a, p b = 1 - p a := by linarith
        rw [hsum_er]
      · intro c hc hcz
        have hca : c ≠ a := (Finset.mem_erase.mp hc).1
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [g, hca, hcz]
      · intro h
        exact absurd (Finset.mem_erase.mpr ⟨hz' k, Finset.mem_univ _⟩) h
    rw [ha_part, hne_part]
    ring
  calc (∑ w ∈ A0, trainProb p w) * (∑ y : Fin n → Y, trainProb p y * F y)
      = ∑ w ∈ A0, ∑ y : Fin n → Y, trainProb p w * trainProb p y * F y := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ w ∈ A0, ∑ y : Fin n → Y, trainProb p w * trainProb p y * F (merge w y) := by
        refine Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (hF_le w hw y)
          (mul_nonneg (trainProb_nonneg hp.1 w) (trainProb_nonneg hp.1 y))
    _ = ∑ z ∈ A0, F z * (∑ w ∈ A0, ∑ y : Fin n → Y,
          if merge w y = z then trainProb p w * trainProb p y else 0) := by
        have hrew : ∀ w ∈ A0, ∀ y : Fin n → Y,
            trainProb p w * trainProb p y * F (merge w y) =
            ∑ z ∈ A0, F z * (if merge w y = z then trainProb p w * trainProb p y else 0) := by
          intro w hw y
          rw [Finset.sum_eq_single (merge w y)]
          · simp [mul_comm]
          · intro z _ hz; simp [Ne.symm hz]
          · intro h; exact absurd (hmerge_mem w hw y) h
        calc ∑ w ∈ A0, ∑ y : Fin n → Y, trainProb p w * trainProb p y * F (merge w y)
            = ∑ w ∈ A0, ∑ y : Fin n → Y, ∑ z ∈ A0,
                F z * (if merge w y = z then trainProb p w * trainProb p y else 0) :=
              Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun y _ => hrew w hw y
          _ = ∑ z ∈ A0, ∑ w ∈ A0, ∑ y : Fin n → Y,
                F z * (if merge w y = z then trainProb p w * trainProb p y else 0) := by
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext y
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => Finset.sum_comm
          _ = ∑ z ∈ A0, F z * (∑ w ∈ A0, ∑ y : Fin n → Y,
                if merge w y = z then trainProb p w * trainProb p y else 0) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ w ∈ A0, trainProb p w * F w := by
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [hpush z hz, mul_comm]

/-- Negative association MGF product bound for missing-symbol indicators. -/
private lemma missingMass_mgf_prod_le {n : ℕ} (p : Y → ℝ) (hp : IsProbVec p)
    (S : Finset Y) (c : Y → ℝ) (hc0 : ∀ u ∈ S, 0 ≤ c u) (hc1 : ∀ u ∈ S, c u ≤ 1) :
    ∑ y : Fin n → Y, trainProb p y * (∏ u ∈ S, if countY y u = 0 then c u else 1) ≤
      ∏ u ∈ S, ∑ y : Fin n → Y, trainProb p y * (if countY y u = 0 then c u else 1) := by
  induction S using Finset.induction_on with
  | empty => simp [sum_trainProb hp.2]
  | @insert a S ha ih =>
    have hc0' : ∀ u ∈ S, 0 ≤ c u := fun u hu => hc0 u (Finset.mem_insert_of_mem hu)
    have hc1' : ∀ u ∈ S, c u ≤ 1 := fun u hu => hc1 u (Finset.mem_insert_of_mem hu)
    have hca0 : 0 ≤ c a := hc0 a (Finset.mem_insert_self a S)
    have hca1 : c a ≤ 1 := hc1 a (Finset.mem_insert_self a S)
    let F : (Fin n → Y) → ℝ := fun y => ∏ u ∈ S, if countY y u = 0 then c u else 1
    have hsplit : ∀ y : Fin n → Y,
        (if countY y a = 0 then c a else 1) =
        1 - (1 - c a) * (if countY y a = 0 then (1 : ℝ) else 0) := by
      intro y; split_ifs <;> ring
    have hLHS :
        (∑ y : Fin n → Y, trainProb p y *
          (∏ u ∈ insert a S, if countY y u = 0 then c u else 1)) =
        (∑ y : Fin n → Y, trainProb p y * F y) -
          (1 - c a) * (∑ y : Fin n → Y, trainProb p y *
            (if countY y a = 0 then (1 : ℝ) else 0) * F y) := by
      have hterm : ∀ y : Fin n → Y,
          trainProb p y * (∏ u ∈ insert a S, if countY y u = 0 then c u else 1) =
          trainProb p y * F y -
            (1 - c a) * (trainProb p y * (if countY y a = 0 then (1 : ℝ) else 0) * F y) := by
        intro y
        rw [Finset.prod_insert ha, hsplit y]
        dsimp only [F]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have ha_exp :
        (∑ y : Fin n → Y, trainProb p y * (if countY y a = 0 then c a else 1)) =
        1 - (1 - c a) * (∑ y : Fin n → Y, trainProb p y *
          (if countY y a = 0 then (1 : ℝ) else 0)) := by
      have hterm : ∀ y : Fin n → Y,
          trainProb p y * (if countY y a = 0 then c a else 1) =
          trainProb p y -
            (1 - c a) * (trainProb p y * (if countY y a = 0 then (1 : ℝ) else 0)) := by
        intro y; rw [hsplit y]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_trainProb hp.2]
    have ha_nn : 0 ≤ ∑ y : Fin n → Y, trainProb p y * (if countY y a = 0 then c a else 1) := by
      refine Finset.sum_nonneg fun y _ => mul_nonneg (trainProb_nonneg hp.1 y) ?_
      split_ifs <;> linarith
    have hcoup := expect_zero_mul_ge (n := n) p hp a S ha c hc0' hc1'
    rw [Finset.prod_insert ha, hLHS]
    calc (∑ y : Fin n → Y, trainProb p y * F y) -
          (1 - c a) * (∑ y : Fin n → Y, trainProb p y *
            (if countY y a = 0 then (1 : ℝ) else 0) * F y)
        ≤ (∑ y : Fin n → Y, trainProb p y * F y) -
          (1 - c a) * ((∑ w : Fin n → Y, trainProb p w *
            (if countY w a = 0 then (1 : ℝ) else 0)) *
            (∑ y : Fin n → Y, trainProb p y * F y)) := by
          have := mul_le_mul_of_nonneg_left hcoup (by linarith : 0 ≤ 1 - c a)
          linarith
      _ = (∑ y : Fin n → Y, trainProb p y * (if countY y a = 0 then c a else 1)) *
          (∑ y : Fin n → Y, trainProb p y * F y) := by rw [ha_exp]; ring
      _ ≤ (∑ y : Fin n → Y, trainProb p y * (if countY y a = 0 then c a else 1)) *
          ∏ u ∈ S, ∑ y : Fin n → Y, trainProb p y * (if countY y u = 0 then c u else 1) :=
          mul_le_mul_of_nonneg_left (ih hc0' hc1') ha_nn

/-- Lower-tail concentration for the missing mass `M₀`:
`Pr[E[M₀] - M₀ ≥ √(2 log (6 / δ) / (e * n))] ≤ δ / 6`. -/
private lemma m0Fun_lower_tail (bot : Y) {n : ℕ} (hn : 1 ≤ n) (p : Y → ℝ) (hp : IsProbVec p)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let mu := ∑ y : Fin n → Y, trainProb p y * m0Fun bot p y
    let t := Real.sqrt (2 * Real.log (6 / δ) / (Real.exp 1 * (n : ℝ)))
    ∑ y : Fin n → Y, trainProb p y * (if t ≤ mu - m0Fun bot p y then (1 : ℝ) else 0) ≤ δ / 6 := by
  intro mu t
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h6le : (6 : ℝ) ≤ 6 / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  have hlog_pos : 0 < Real.log (6 / δ) :=
    lt_trans (by norm_num) (lt_of_lt_of_le five_thirds_lt_log_six
      (Real.log_le_log (by norm_num) h6le))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  set lam : ℝ := Real.exp 1 * (n : ℝ) * t
  have hlam_pos : 0 < lam := by positivity
  set S : Finset Y := Finset.univ.filter fun u : Y => u ≠ bot
  -- Chernoff step
  have hcher :
      (∑ y : Fin n → Y, trainProb p y * (if t ≤ mu - m0Fun bot p y then (1 : ℝ) else 0)) ≤
      Real.exp (-lam * t) *
        ∑ y : Fin n → Y, trainProb p y * Real.exp (lam * (mu - m0Fun bot p y)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have htp := trainProb_nonneg hp.1 y
    by_cases hy : t ≤ mu - m0Fun bot p y
    · simp only [hy, ↓reduceIte, mul_one]
      have h1 : 1 ≤ Real.exp (-lam * t) * Real.exp (lam * (mu - m0Fun bot p y)) := by
        rw [← Real.exp_add, ← Real.exp_zero]
        exact Real.exp_le_exp_of_le (by nlinarith)
      nlinarith
    · simp only [hy, ↓reduceIte, mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg htp (Real.exp_pos _).le)
  -- MGF bound via negative association
  have hmgf :
      (∑ y : Fin n → Y, trainProb p y * Real.exp (lam * (mu - m0Fun bot p y))) ≤
      Real.exp (lam ^ 2 / (2 * Real.exp 1 * (n : ℝ))) := by
    have hmu : mu = ∑ u ∈ S, p u * (1 - p u) ^ n := expect_m0Fun bot p hp.2
    have hfact :
        (∑ y : Fin n → Y, trainProb p y * Real.exp (lam * (mu - m0Fun bot p y))) =
        Real.exp (lam * mu) *
          ∑ y : Fin n → Y, trainProb p y *
            (∏ u ∈ S, if countY y u = 0 then Real.exp (-lam * p u) else 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hexp : Real.exp (lam * (mu - m0Fun bot p y)) =
          Real.exp (lam * mu) * ∏ u ∈ S, if countY y u = 0 then Real.exp (-lam * p u) else 1 := by
        rw [show lam * (mu - m0Fun bot p y) = lam * mu + (-lam * m0Fun bot p y) by ring,
          Real.exp_add]
        congr 1
        unfold m0Fun
        rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun u _ => ?_
        by_cases h0 : countY y u = 0 <;> simp [h0]
      rw [hexp]; ring
    rw [hfact]
    have hna := missingMass_mgf_prod_le (n := n) p hp S (fun u => Real.exp (-lam * p u))
      (fun u _ => (Real.exp_pos _).le)
      (fun u _ => Real.exp_le_one_iff.mpr (by nlinarith [hp.1 u]))
    have h1d : ∀ u ∈ S,
        Real.exp (lam * (p u * (1 - p u) ^ n)) *
          (∑ y : Fin n → Y, trainProb p y *
            (if countY y u = 0 then Real.exp (-lam * p u) else 1)) ≤
        Real.exp (lam ^ 2 * p u / (2 * Real.exp 1 * (n : ℝ))) := by
      intro u _
      have hpu0 : 0 ≤ p u := hp.1 u
      have hpu1 : p u ≤ 1 := by
        have := Finset.single_le_sum (fun v _ => hp.1 v) (Finset.mem_univ u)
        rwa [hp.2] at this
      have hsum_u :
          (∑ y : Fin n → Y, trainProb p y *
            (if countY y u = 0 then Real.exp (-lam * p u) else 1)) =
          1 - (1 - p u) ^ n * (1 - Real.exp (-lam * p u)) := by
        have hrew : ∀ y : Fin n → Y,
            trainProb p y * (if countY y u = 0 then Real.exp (-lam * p u) else 1) =
            trainProb p y - (1 - Real.exp (-lam * p u)) *
              (trainProb p y * (if countY y u = 0 then (1 : ℝ) else 0)) := by
          intro y; by_cases h0 : countY y u = 0 <;> simp [h0]; ring
        simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_trainProb hp.2,
          sum_trainProb_count_eq_zero p hp.2 u]
        ring
      rw [hsum_u]
      set r : ℝ := (1 - p u) ^ n
      have hr0 : 0 ≤ r := pow_nonneg (by linarith) n
      have hlin : 1 - r * (1 - Real.exp (-lam * p u)) ≤
          Real.exp (-(r * (1 - Real.exp (-lam * p u)))) := by
        linarith [Real.add_one_le_exp (-(r * (1 - Real.exp (-lam * p u))))]
      have htaylor : Real.exp (-lam * p u) ≤ 1 - lam * p u + (lam * p u) ^ 2 / 2 := by
        have := exp_neg_le_one_sub_add_sq (mul_nonneg hlam_pos.le hpu0)
        simpa [neg_mul] using this
      have hpr_bound : p u * r ≤ 1 / (Real.exp 1 * (n : ℝ)) := by
        have hr_exp : r ≤ Real.exp (-(n : ℝ) * p u) := one_sub_pow_le_exp_neg hpu1 n
        have h1 : (n : ℝ) * (p u * r) ≤ Real.exp (-1) := by
          calc (n : ℝ) * (p u * r)
              ≤ (n : ℝ) * (p u * Real.exp (-(n : ℝ) * p u)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_exp hpu0) hn_pos.le
            _ = ((n : ℝ) * p u) * Real.exp (-((n : ℝ) * p u)) := by ring_nf
            _ ≤ Real.exp (-1) := mul_exp_neg_le _
        rw [Real.exp_neg] at h1
        rw [le_div_iff₀ (mul_pos he_pos hn_pos)]
        have h2 := mul_le_mul_of_nonneg_left h1 he_pos.le
        rw [mul_inv_cancel₀ he_pos.ne'] at h2
        linarith
      calc Real.exp (lam * (p u * r)) * (1 - r * (1 - Real.exp (-lam * p u)))
          ≤ Real.exp (lam * (p u * r)) * Real.exp (-(r * (1 - Real.exp (-lam * p u)))) :=
            mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
        _ = Real.exp (r * (lam * p u - 1 + Real.exp (-lam * p u))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (r * ((lam * p u) ^ 2 / 2)) :=
            Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_left (by linarith) hr0)
        _ = Real.exp ((lam ^ 2 * p u / 2) * (p u * r)) := by congr 1; ring
        _ ≤ Real.exp ((lam ^ 2 * p u / 2) * (1 / (Real.exp 1 * (n : ℝ)))) :=
            Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_left hpr_bound (by positivity))
        _ = Real.exp (lam ^ 2 * p u / (2 * Real.exp 1 * (n : ℝ))) := by congr 1; ring
    have hmul_prod :
        Real.exp (lam * mu) *
          ∏ u ∈ S, ∑ y : Fin n → Y, trainProb p y *
            (if countY y u = 0 then Real.exp (-lam * p u) else 1) =
        ∏ u ∈ S, (Real.exp (lam * (p u * (1 - p u) ^ n)) *
          ∑ y : Fin n → Y, trainProb p y *
            (if countY y u = 0 then Real.exp (-lam * p u) else 1)) := by
      rw [hmu, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    calc Real.exp (lam * mu) *
          ∑ y : Fin n → Y, trainProb p y *
            (∏ u ∈ S, if countY y u = 0 then Real.exp (-lam * p u) else 1)
        ≤ Real.exp (lam * mu) *
          ∏ u ∈ S, ∑ y : Fin n → Y, trainProb p y *
            (if countY y u = 0 then Real.exp (-lam * p u) else 1) :=
          mul_le_mul_of_nonneg_left hna (Real.exp_pos _).le
      _ = ∏ u ∈ S, (Real.exp (lam * (p u * (1 - p u) ^ n)) *
          ∑ y : Fin n → Y, trainProb p y *
            (if countY y u = 0 then Real.exp (-lam * p u) else 1)) := hmul_prod
      _ ≤ ∏ u ∈ S, Real.exp (lam ^ 2 * p u / (2 * Real.exp 1 * (n : ℝ))) := by
          refine prod_le_prod_nonneg S (fun u _ => mul_nonneg (Real.exp_pos _).le
            (Finset.sum_nonneg fun y _ => mul_nonneg (trainProb_nonneg hp.1 y)
              (by split_ifs <;> positivity))) h1d
      _ = Real.exp (∑ u ∈ S, lam ^ 2 * p u / (2 * Real.exp 1 * (n : ℝ))) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (lam ^ 2 / (2 * Real.exp 1 * (n : ℝ))) := by
          apply Real.exp_le_exp_of_le
          have hsum_eq :
              (∑ u ∈ S, lam ^ 2 * p u / (2 * Real.exp 1 * (n : ℝ))) =
              (∑ u ∈ S, p u) * (lam ^ 2 / (2 * Real.exp 1 * (n : ℝ))) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun u _ => by ring
          rw [hsum_eq]
          have hpS : ∑ u ∈ S, p u ≤ 1 := by
            calc ∑ u ∈ S, p u ≤ ∑ u : Y, p u :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun v _ _ => hp.1 v
              _ = 1 := hp.2
          have hfac_nn : 0 ≤ lam ^ 2 / (2 * Real.exp 1 * (n : ℝ)) := by positivity
          nlinarith
  have hfinal : Real.exp (-lam * t) * Real.exp (lam ^ 2 / (2 * Real.exp 1 * (n : ℝ))) = δ / 6 := by
    rw [← Real.exp_add]
    have htsq : t ^ 2 = 2 * Real.log (6 / δ) / (Real.exp 1 * (n : ℝ)) :=
      Real.sq_sqrt (by positivity)
    have hexp : -lam * t + lam ^ 2 / (2 * Real.exp 1 * (n : ℝ)) = -Real.log (6 / δ) := by
      have h1 : -lam * t + lam ^ 2 / (2 * Real.exp 1 * (n : ℝ)) =
          -(Real.exp 1 * (n : ℝ) * t ^ 2 / 2) := by
        simp only [lam]
        field_simp [he_pos.ne', hn_pos.ne']
        ring
      rw [h1, htsq]
      field_simp [he_pos.ne', hn_pos.ne']
    rw [hexp, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  exact hcher.trans ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans_eq hfinal)

end GoodTuring

section MainResult

/-- Corollary 1 (Kalai–Vempala, arXiv:2311.14648v3, Sec. 5, p. 13), finite special case. -/
public theorem hallucination_rate_lower_bound
    {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq Y]
    (f : X → Y) (_hf : Function.Surjective f) (bot : Y)
    (w : ι → ℝ) (D : ι → X → ℝ) (δ s : ℝ) (b n : ℕ)
    (A : (Fin n → X) → X → ℝ)
    (hw : IsProbVec w)
    (hD : ∀ i, IsProbVec (D i))
    (hA : ∀ x, IsProbVec (A x))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (_hb : 1 ≤ b) (hn : 1 ≤ n)
    (hsparse : IsSparse f bot w D s) (hreg : IsRegular f bot w D n) :
    1 - δ ≤ ∑ i, w i * ∑ x, trainProb (D i) x *
      (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
        3 * Real.exp (-s) / δ - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) ≤
        ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y then (1 : ℝ) else 0) := by
  by_cases hn10 : n ≤ 10
  · have hsqrt1 := one_le_sqrt_six_log_div hδ0 hδ1 hn hn10
    have hgood : ∀ (i : ι) (x : Fin n → X),
        monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
          3 * Real.exp (-s) / δ - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) ≤
        ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y := by
      intro i x
      have hmf := monofactRate_le_one f bot hn x
      have hmis : 0 ≤ mis b (pushforward f (A x)) (pushforward f (D i)) := by
        change 0 ≤ (1 / 2 : ℝ) * ∑ y : Y, _
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have hexp_pos : 0 ≤ 3 * Real.exp (-s) / δ := by positivity
      have hh_nn : 0 ≤ ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y :=
        Finset.sum_nonneg fun y _ => (isProbVec_pushforward f (hA x)).1 y
      linarith
    have hsum1 :
        (∑ i, w i * ∑ x, trainProb (D i) x *
          (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
            3 * Real.exp (-s) / δ - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) ≤
            ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y then (1 : ℝ) else 0)) = 1 := by
      have hinner : ∀ i : ι,
          (∑ x : Fin n → X, trainProb (D i) x *
            (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
              3 * Real.exp (-s) / δ - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) ≤
              ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
              then (1 : ℝ) else 0)) = 1 := by
        intro i
        have hcongr :
            (∑ x : Fin n → X, trainProb (D i) x *
              (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
                3 * Real.exp (-s) / δ - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) ≤
                ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
                then (1 : ℝ) else 0)) =
            ∑ x : Fin n → X, trainProb (D i) x :=
          Finset.sum_congr rfl fun x _ => by simp only [hgood i x, ↓reduceIte, mul_one]
        rw [hcongr, sum_trainProb (hD i).2]
      simp_rw [hinner, mul_one, hw.2]
    linarith
  · have hn11 : 11 ≤ n := by omega
    let gap : ι → (Fin n → X) → ℝ := fun i x =>
      max (∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
        mis b (pushforward f (A x)) (pushforward f (D i)) -
        ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y) 0
    let t0 : ℝ := 3 * Real.exp (-s) / δ
    let t1 : ℝ := Real.sqrt (2 * Real.log (6 / δ) / (n : ℝ))
    let t2 : ℝ := Real.sqrt (2 * Real.log (6 / δ) / (Real.exp 1 * (n : ℝ)))
    let T : ℝ := Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ))
    have ht0_pos : 0 < t0 := by positivity
    -- Event B₁ via Markov's inequality
    have hB1 :
        (∑ i, w i * ∑ x, trainProb (D i) x * (if t0 ≤ gap i x then (1 : ℝ) else 0)) ≤
        2 * δ / 3 := by
      have hmarkov :
          t0 * (∑ i, w i * ∑ x, trainProb (D i) x * (if t0 ≤ gap i x then (1 : ℝ) else 0)) ≤
          ∑ i, w i * ∑ x, trainProb (D i) x * gap i x := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [show t0 * (w i * ∑ x, trainProb (D i) x * (if t0 ≤ gap i x then (1 : ℝ) else 0)) =
            w i * (t0 * ∑ x, trainProb (D i) x * (if t0 ≤ gap i x then (1 : ℝ) else 0)) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (hw.1 i)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have htp := trainProb_nonneg (hD i).1 x
        by_cases h : t0 ≤ gap i x
        · simp only [h, ↓reduceIte, mul_one]; nlinarith
        · simp only [h, ↓reduceIte, mul_zero]
          exact mul_nonneg htp (le_max_right _ _)
      have hexp := expect_hallucination_gap_joint_le f bot w D s b n A hw hD hA hsparse hreg
      have hle : t0 * (∑ i, w i * ∑ x, trainProb (D i) x *
          (if t0 ≤ gap i x then (1 : ℝ) else 0)) ≤ 2 * Real.exp (-s) := hmarkov.trans hexp
      have hdiv : (2 * Real.exp (-s)) / t0 = 2 * δ / 3 := by
        simp only [t0]
        field_simp [hδ0.ne', (Real.exp_pos (-s)).ne']
      rw [← hdiv, le_div_iff₀ ht0_pos, mul_comm]
      exact hle
    -- Event B₂ per world i via pushforward to Y
    have hB2 : ∀ i : ι,
        (∑ x : Fin n → X, trainProb (D i) x *
          (if T < r1Fun bot (f ∘ x) - m0Fun bot (pushforward f (D i)) (f ∘ x)
            then (1 : ℝ) else 0)) ≤ δ / 3 := by
      intro i
      let p : Y → ℝ := pushforward f (D i)
      have hp : IsProbVec p := isProbVec_pushforward f (hD i)
      rw [sum_trainProb_pushforward f (D i) (fun y =>
        if T < r1Fun bot y - m0Fun bot p y then (1 : ℝ) else 0)]
      let mu1 : ℝ := ∑ y : Fin n → Y, trainProb p y * r1Fun bot y
      let mu0 : ℝ := ∑ y : Fin n → Y, trainProb p y * m0Fun bot p y
      have hdiff : mu1 - mu0 ≤ 1 / (Real.exp 1 * ((n : ℝ) - 1)) :=
        expect_r1_sub_m0_le bot (by omega) p hp
      have hhead := good_turing_headroom hδ0 hδ1 hn11
      have hunion : ∀ y : Fin n → Y,
          (if T < r1Fun bot y - m0Fun bot p y then (1 : ℝ) else 0) ≤
          (if t1 ≤ r1Fun bot y - mu1 then (1 : ℝ) else 0) +
          (if t2 ≤ mu0 - m0Fun bot p y then (1 : ℝ) else 0) := by
        intro y
        by_cases hbad : T < r1Fun bot y - m0Fun bot p y
        · simp only [hbad, ↓reduceIte]
          by_cases h1 : t1 ≤ r1Fun bot y - mu1
          · simp only [h1, ↓reduceIte]; split_ifs <;> linarith
          · have h2 : t2 ≤ mu0 - m0Fun bot p y := by linarith
            simp only [h1, h2, ↓reduceIte]; linarith
        · simp only [hbad, ↓reduceIte]; split_ifs <;> linarith
      calc ∑ y : Fin n → Y, trainProb p y *
            (if T < r1Fun bot y - m0Fun bot p y then (1 : ℝ) else 0)
          ≤ ∑ y : Fin n → Y, trainProb p y *
            ((if t1 ≤ r1Fun bot y - mu1 then (1 : ℝ) else 0) +
             (if t2 ≤ mu0 - m0Fun bot p y then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hunion y) (trainProb_nonneg hp.1 y)
        _ = (∑ y : Fin n → Y, trainProb p y * (if t1 ≤ r1Fun bot y - mu1 then (1 : ℝ) else 0)) +
            (∑ y : Fin n → Y, trainProb p y *
              (if t2 ≤ mu0 - m0Fun bot p y then (1 : ℝ) else 0)) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
        _ ≤ δ / 6 + δ / 6 := add_le_add
            (r1Fun_upper_tail bot hn p hp hδ0 hδ1) (m0Fun_lower_tail bot hn p hp hδ0 hδ1)
        _ = δ / 3 := by ring
    -- Combine B₁ and B₂ by union bound
    have hpt : ∀ (i : ι) (x : Fin n → X),
        (1 : ℝ) -
          (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
            t0 - T ≤ ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
            then (1 : ℝ) else 0) ≤
        (if t0 ≤ gap i x then (1 : ℝ) else 0) +
        (if T < r1Fun bot (f ∘ x) - m0Fun bot (pushforward f (D i)) (f ∘ x)
          then (1 : ℝ) else 0) := by
      intro i x
      by_cases hg : monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
          t0 - T ≤ ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
      · simp only [hg, ↓reduceIte, sub_self]; split_ifs <;> linarith
      · simp only [hg, ↓reduceIte, sub_zero]
        have hmf_eq : monofactRate f bot x = r1Fun bot (f ∘ x) := rfl
        have hm0_eq : m0Fun bot (pushforward f (D i)) (f ∘ x) =
            ∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y :=
          m0Fun_eq_sum_sdiff bot (pushforward f (D i)) (f ∘ x)
        have hgap_ge :
            ∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
              mis b (pushforward f (A x)) (pushforward f (D i)) -
              ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y ≤ gap i x :=
          le_max_left _ _
        by_cases h1 : t0 ≤ gap i x
        · simp only [h1, ↓reduceIte]; split_ifs <;> linarith
        · have h2 : T < r1Fun bot (f ∘ x) - m0Fun bot (pushforward f (D i)) (f ∘ x) := by
            linarith
          simp only [h1, h2, ↓reduceIte]; linarith
    have hbad_le :
        1 - (∑ i, w i * ∑ x, trainProb (D i) x *
          (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
            t0 - T ≤ ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
            then (1 : ℝ) else 0)) ≤ δ := by
      have hsub_eq :
          1 - (∑ i, w i * ∑ x, trainProb (D i) x *
            (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
              t0 - T ≤ ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
              then (1 : ℝ) else 0)) =
          ∑ i, w i * ∑ x, trainProb (D i) x *
            (1 - (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
              t0 - T ≤ ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
              then (1 : ℝ) else 0)) := by
        symm
        calc ∑ i, w i * ∑ x, trainProb (D i) x *
              (1 - (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
                t0 - T ≤ ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
                then (1 : ℝ) else 0))
            = ∑ i, (w i * ∑ x, trainProb (D i) x -
                w i * ∑ x, trainProb (D i) x *
                  (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
                    t0 - T ≤ ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
                    then (1 : ℝ) else 0)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← mul_sub, ← Finset.sum_sub_distrib]
              exact congrArg (w i * ·) (Finset.sum_congr rfl fun x _ => by ring)
          _ = (∑ i, w i * ∑ x, trainProb (D i) x) -
              ∑ i, w i * ∑ x, trainProb (D i) x *
                (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
                  t0 - T ≤ ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
                  then (1 : ℝ) else 0) := Finset.sum_sub_distrib _ _
          _ = 1 - ∑ i, w i * ∑ x, trainProb (D i) x *
                (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
                  t0 - T ≤ ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
                  then (1 : ℝ) else 0) := by
              congr 1
              simp [sum_trainProb (hD _).2, hw.2]
      rw [hsub_eq]
      calc ∑ i, w i * ∑ x, trainProb (D i) x *
            (1 - (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
              t0 - T ≤ ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
              then (1 : ℝ) else 0))
          ≤ ∑ i, w i * ∑ x, trainProb (D i) x *
            ((if t0 ≤ gap i x then (1 : ℝ) else 0) +
             (if T < r1Fun bot (f ∘ x) - m0Fun bot (pushforward f (D i)) (f ∘ x)
               then (1 : ℝ) else 0)) := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_left (hpt i x) (trainProb_nonneg (hD i).1 x)) (hw.1 i)
        _ = (∑ i, w i * ∑ x, trainProb (D i) x * (if t0 ≤ gap i x then (1 : ℝ) else 0)) +
            (∑ i, w i * ∑ x, trainProb (D i) x *
              (if T < r1Fun bot (f ∘ x) - m0Fun bot (pushforward f (D i)) (f ∘ x)
                then (1 : ℝ) else 0)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
        _ ≤ 2 * δ / 3 + ∑ i, w i * (δ / 3) :=
            add_le_add hB1 (Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hB2 i) (hw.1 i))
        _ = δ := by rw [← Finset.sum_mul, hw.2, one_mul]; ring
    linarith

end MainResult

end Cslib.MachineLearning.CalibratedHallucination.Bound
