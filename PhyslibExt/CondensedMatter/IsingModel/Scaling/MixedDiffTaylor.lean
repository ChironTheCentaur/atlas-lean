/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# Rung D3: factorial derivative bounds, Taylor, and a limit of smooth functions

* `hasSum_taylor_of_bound`: if `g` is `C^∞` and `‖D^k g (z)‖ ≤ M R^k k!` on `ball x₀ s`, then
  for `‖y‖ < s` and `R ‖y‖ ≤ 1/4` the Taylor series of `g` at `x₀` sums to `g (x₀ + y)`
  (Mathlib's integral-remainder Taylor `map_add_eq_sum_add_integral_iteratedFDeriv`, remainder
  `≤ M (n+1) 4^{-(n+1)}`);
* `analyticAt_of_tendsto_smooth`: if smooth `g i` obey such bounds uniformly in `i` and converge
  pointwise to `f` on `ball x₀ s`, then `f` is analytic at `x₀`. The Taylor coefficients of the
  `g i` lie in the compact set `∏_k closedBall 0 (M R^k)` (finite dimension), a subsequence
  converges coefficientwise, and Tannery's theorem (`tendsto_tsum_of_dominated_convergence`)
  passes the series to the limit.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.SepAnalytic

open Finset Metric Filter Topology Nat
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous multilinear maps between finite-dimensional spaces form a finite-dimensional
space (local instance; Mathlib has the algebraic `Module.Finite.multilinearMap`). -/
theorem finiteDimensional_cmm [FiniteDimensional ℝ E] (k : ℕ) :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ) :=
  Module.Finite.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ))
    (fun a b h => ContinuousMultilinearMap.ext fun v => by
      simpa using congrArg (fun F => F v) h)

/-- The `k`-th Taylor term, bounded by `M (R ‖y‖)^k`. -/
theorem norm_taylor_term_le {g : E → ℝ} {x₀ y : E} {M R : ℝ} {k : ℕ}
    (hb : ‖iteratedFDeriv ℝ k g x₀‖ ≤ M * R ^ k * k !) :
    ‖(k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k g x₀ (fun _ => y)‖ ≤ M * (R * ‖y‖) ^ k := by
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h1 := (iteratedFDeriv ℝ k g x₀).le_opNorm (fun _ => y)
  rw [show ∏ _i : Fin k, ‖y‖ = ‖y‖ ^ k by simp] at h1
  rw [norm_smul, norm_inv, Real.norm_natCast, mul_pow]
  calc (k ! : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k g x₀ (fun _ => y)‖
      ≤ (k ! : ℝ)⁻¹ * (M * R ^ k * k ! * ‖y‖ ^ k) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_right hb (by positivity))
    _ = M * (R ^ k * ‖y‖ ^ k) := by field_simp

/-- **Taylor with factorial bounds.** -/
theorem hasSum_taylor_of_bound {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {x₀ : E} {s M R : ℝ}
    (hb : ∀ k : ℕ, ∀ z ∈ ball x₀ s, ‖iteratedFDeriv ℝ k g z‖ ≤ M * R ^ k * k !)
    {y : E} (hy : ‖y‖ < s) (hR : 0 ≤ R) (hyR : R * ‖y‖ ≤ 1 / 4) :
    HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k g x₀ (fun _ => y)) (g (x₀ + y)) := by
  have hx₀ : x₀ ∈ ball x₀ s := mem_ball_self ((norm_nonneg y).trans_lt hy)
  have hM : 0 ≤ M := by
    have := (norm_nonneg _).trans (hb 0 x₀ hx₀)
    simpa using this
  have hq : 0 ≤ R * ‖y‖ := mul_nonneg hR (norm_nonneg y)
  have hsum : Summable (fun k : ℕ => ‖(k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k g x₀ (fun _ => y)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_taylor_term_le (hb k x₀ hx₀)) ?_
    exact (summable_geometric_of_lt_one hq (by linarith)).mul_left M
  rw [(hsum.of_norm).hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
  -- partial sums = g (x₀ + y) - remainder
  have hT : ∀ n : ℕ, ∑ k ∈ range (n + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k g x₀ (fun _ => y) =
      g (x₀ + y) - (n ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) g (x₀ + t • y) (fun _ => y) := by
    intro n
    rw [map_add_eq_sum_add_integral_iteratedFDeriv (fun t _ => (hg.of_le (by
      exact_mod_cast le_top)).contDiffAt)]
    ring
  simp_rw [hT]
  rw [show 𝓝 (g (x₀ + y)) = 𝓝 (g (x₀ + y) - 0) by rw [sub_zero]]
  refine tendsto_const_nhds.sub ?_
  -- the remainder is at most `M (n+1) 4^{-(n+1)} ≤ M 2^{-(n+1)}`
  refine squeeze_zero_norm (a := fun n : ℕ => M * (1 / 2) ^ (n + 1)) (fun n => ?_) ?_
  · have hint : ‖∫ t in (0 : ℝ)..1,
        (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) g (x₀ + t • y) (fun _ => y)‖ ≤
        M * R ^ (n + 1) * (n + 1) ! * ‖y‖ ^ (n + 1) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (f := fun t => (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) g (x₀ + t • y) (fun _ => y))
        (C := M * R ^ (n + 1) * (n + 1) ! * ‖y‖ ^ (n + 1)) (by
          intro t ht
          rw [Set.uIoc_of_le zero_le_one] at ht
          have ht0 : 0 ≤ t := ht.1.le
          have ht1 : t ≤ 1 := ht.2
          have hz : x₀ + t • y ∈ ball x₀ s := by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
            calc t * ‖y‖ ≤ 1 * ‖y‖ := by gcongr
              _ < s := by simpa using hy
          have h1 := (iteratedFDeriv ℝ (n + 1) g (x₀ + t • y)).le_opNorm (fun _ => y)
          rw [show ∏ _i : Fin (n + 1), ‖y‖ = ‖y‖ ^ (n + 1) by simp] at h1
          rw [norm_smul, norm_pow, Real.norm_of_nonneg (by linarith)]
          calc (1 - t) ^ n * ‖iteratedFDeriv ℝ (n + 1) g (x₀ + t • y) (fun _ => y)‖
              ≤ 1 * (M * R ^ (n + 1) * (n + 1) ! * ‖y‖ ^ (n + 1)) := by
                gcongr
                · exact pow_le_one₀ (by linarith) (by linarith)
                · exact h1.trans (mul_le_mul_of_nonneg_right (hb _ _ hz) (by positivity))
            _ = _ := one_mul _)
      simpa using this
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    rw [norm_smul, norm_inv, Real.norm_natCast]
    calc (n ! : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1,
          (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) g (x₀ + t • y) (fun _ => y)‖
        ≤ (n ! : ℝ)⁻¹ * (M * R ^ (n + 1) * (n + 1) ! * ‖y‖ ^ (n + 1)) := by gcongr
      _ = M * ((n + 1 : ℕ) : ℝ) * (R * ‖y‖) ^ (n + 1) := by
        rw [Nat.factorial_succ]; push_cast; field_simp; ring
      _ ≤ M * (2 : ℝ) ^ (n + 1) * (1 / 4) ^ (n + 1) := by
        gcongr
        exact_mod_cast (Nat.lt_two_pow_self).le
      _ = M * (1 / 2) ^ (n + 1) := by
        rw [mul_assoc, ← mul_pow]; norm_num
  · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul M

/-- **Limit of smooth functions with uniform factorial bounds is analytic.** -/
theorem analyticAt_of_tendsto_smooth [FiniteDimensional ℝ E] {f : E → ℝ} {x₀ : E}
    {g : ℕ → E → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i)) {s M R : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hb : ∀ i, ∀ k : ℕ, ∀ z ∈ ball x₀ s, ‖iteratedFDeriv ℝ k (g i) z‖ ≤ M * R ^ k * k !)
    (hlim : ∀ y : E, ‖y‖ < s → Tendsto (fun i => g i (x₀ + y)) atTop (𝓝 (f (x₀ + y)))) :
    AnalyticAt ℝ f x₀ := by
  have hx₀ : x₀ ∈ ball x₀ s := mem_ball_self hs
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hb 0 0 x₀ hx₀)
  -- Taylor coefficients of the `g i`
  let c : ℕ → (k : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ :=
    fun i k => (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k (g i) x₀
  have hc : ∀ i k, ‖c i k‖ ≤ M * R ^ k := by
    intro i k
    have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    simp only [c, norm_smul, norm_inv, Real.norm_natCast]
    calc (k ! : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k (g i) x₀‖ ≤ (k ! : ℝ)⁻¹ * (M * R ^ k * k !) := by
          gcongr; exact hb i k x₀ hx₀
      _ = M * R ^ k := by field_simp
  have := fun k => finiteDimensional_cmm (E := E) k
  have hK : IsCompact (Set.pi Set.univ fun k : ℕ =>
      closedBall (0 : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ) (M * R ^ k)) :=
    isCompact_univ_pi fun k => isCompact_closedBall _ _
  obtain ⟨a, ha, ψ, hψ, hlimc⟩ := hK.tendsto_subseq (x := c) fun i k _ => by
    simpa using hc i k
  have ha' : ∀ k, ‖a k‖ ≤ M * R ^ k := fun k => by simpa using ha k (Set.mem_univ k)
  -- the radius
  set r : ℝ := min (s / 2) (1 / (4 * R)) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by positivity)
  have hrs : r < s := (min_le_left _ _).trans_lt (by linarith)
  have hrR : R * r ≤ 1 / 4 := by
    calc R * r ≤ R * (1 / (4 * R)) := by gcongr; exact min_le_right _ _
      _ = 1 / 4 := by field_simp
  let p : FormalMultilinearSeries ℝ E ℝ := a
  refine ⟨p, ENNReal.ofReal r, ?_⟩
  refine ⟨?_, by simpa using hr0, ?_⟩
  · rw [ENNReal.ofReal, show ((r.toNNReal : NNReal) : ENNReal) = (r.toNNReal : ENNReal) from rfl]
    refine p.le_radius_of_bound M fun n => ?_
    rw [Real.coe_toNNReal _ hr0.le]
    calc ‖p n‖ * r ^ n ≤ M * R ^ n * r ^ n := by gcongr; exact ha' n
      _ = M * (R * r) ^ n := by rw [mul_pow, mul_assoc]
      _ ≤ M * 1 := by
        gcongr
        exact pow_le_one₀ (by positivity) (by linarith)
      _ = M := mul_one M
  · intro y hy
    have hyr : ‖y‖ < r := by
      rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hr0, dist_zero_right] at hy
      exact hy
    have hys : ‖y‖ < s := hyr.trans hrs
    have hyR : R * ‖y‖ ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hyr.le hR.le).trans hrR
    have hq : 0 ≤ R * ‖y‖ := mul_nonneg hR.le (norm_nonneg y)
    have hbound : Summable (fun k : ℕ => M * (R * ‖y‖) ^ k) :=
      (summable_geometric_of_lt_one hq (by linarith)).mul_left M
    have hnorm : ∀ {k : ℕ} (b : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ),
        ‖b‖ ≤ M * R ^ k → ‖b (fun _ => y)‖ ≤ M * (R * ‖y‖) ^ k := by
      intro k b hb'
      have h1 := b.le_opNorm (fun _ => y)
      rw [show ∏ _i : Fin k, ‖y‖ = ‖y‖ ^ k by simp] at h1
      calc ‖b (fun _ => y)‖ ≤ ‖b‖ * ‖y‖ ^ k := h1
        _ ≤ M * R ^ k * ‖y‖ ^ k := by gcongr
        _ = M * (R * ‖y‖) ^ k := by rw [mul_pow, mul_assoc]
    have hsa : Summable (fun k : ℕ => p k (fun _ => y)) :=
      Summable.of_norm_bounded hbound fun k => hnorm _ (ha' k)
    refine hsa.hasSum_iff.2 ?_
    -- along the subsequence, `g (ψ i) (x₀ + y) = ∑ c (ψ i) k y^k → ∑ a k y^k`
    have htend : Tendsto (fun i => ∑' k, c (ψ i) k (fun _ => y)) atTop
        (𝓝 (∑' k, p k (fun _ => y))) := by
      refine tendsto_tsum_of_dominated_convergence hbound (fun k => ?_)
        (Eventually.of_forall fun i k => hnorm _ (hc _ k))
      have := (continuous_apply k).tendsto a |>.comp hlimc
      exact ((continuous_eval_const (fun _ => y)).tendsto _).comp this
    have heq : ∀ i, ∑' k, c (ψ i) k (fun _ => y) = g (ψ i) (x₀ + y) := fun i =>
      (hasSum_taylor_of_bound (hg (ψ i)) (hb (ψ i)) hys hR.le hyR).tsum_eq
    simp_rw [heq] at htend
    exact tendsto_nhds_unique htend ((hlim y hys).comp hψ.tendsto_atTop)

end StatMech.Ising.Scaling.SepAnalytic
