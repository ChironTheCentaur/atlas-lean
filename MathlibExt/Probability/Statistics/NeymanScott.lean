/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.StrongLaw

/-!
# The Neyman–Scott incidental-parameter problem

When all pairs agree, the joint Gaussian log-likelihood is unbounded above as the common
variance decreases to zero.

When the sum of squared within-pair differences is positive, `logLik_max` gives a unique
maximizer over all pair means and positive variances, with pairwise midpoint means and variance
`mleVariance y`.

For independent pairs `y i t ~ N(α i, σ²)`, the within-pair squared differences
`X_i = (y i 0 - y i 1)²` are i.i.d. with law `(N(0, 2 σ²))²` and mean `2 σ²`. Consequently,
`mleVariance` has expectation `σ² / 2` and converges almost surely to `σ² / 2`
(`mleVariance_inconsistent`), while `conditionalVariance` converges almost surely to `σ²`
(`conditionalVariance_consistent`).
-/

@[expose] public section

namespace WantedExt.Probability.Statistics.NeymanScottWanted

/-- **Gaussian log-likelihood of the pairs.** The Gaussian log-likelihood of `n` pairs
`y i 0, y i 1` with pair means `α i` and variance `s > 0`:
`∑_i ∑_t (-(1/2) log (2 π s) - (y_{it} - α_i)² / (2 s))`. -/
noncomputable def logLik {n : ℕ} (y : Fin n → Fin 2 → ℝ) (α : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∑ i, ∑ t, (-(1 / 2) * Real.log (2 * Real.pi * s) - (y i t - α i) ^ 2 / (2 * s))

/-- **No maximum when all pairs agree.** For `n ≥ 1` real pairs with
`y i 0 = y i 1` for every `i`, the log-likelihood at `α_i = y i 0` is unbounded above over `s > 0`:
for every `M` there is `s > 0` with log-likelihood greater than `M`.

Sources: J. Neyman and E. L. Scott, "Consistent estimates based on partially consistent
observations", Econometrica 16 (1948) 1–32; derived. -/
theorem logLik_unbounded {n : ℕ} (hn : 0 < n) (y : Fin n → Fin 2 → ℝ)
    (heq : ∀ i, y i 0 = y i 1) (M : ℝ) :
    ∃ s : ℝ, 0 < s ∧ M < logLik y (fun i => y i 0) s := by
  have hlogLik (s : ℝ) : logLik y (fun i => y i 0) s = -(n : ℝ) * Real.log (2 * Real.pi * s) := by
    calc
      logLik y (fun i => y i 0) s = ∑ _i : Fin n, -Real.log (2 * Real.pi * s) := by
        unfold logLik
        apply Finset.sum_congr rfl
        intro i _
        simp only [Fin.sum_univ_two, heq i, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
          zero_div, sub_zero]
        ring
      _ = -(n : ℝ) * Real.log (2 * Real.pi * s) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, neg_mul]
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hπ : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  let x : ℝ := -(M + 1) / (n : ℝ)
  let s : ℝ := Real.exp x / (2 * Real.pi)
  have hslog : Real.log (2 * Real.pi * s) = x := by
    dsimp [s]
    rw [mul_div_cancel₀ _ hπ.ne', Real.log_exp]
  have hvalue : logLik y (fun i => y i 0) s = M + 1 := by
    rw [hlogLik, hslog]
    dsimp [x]
    rw [← mul_div_assoc, neg_mul_neg, mul_div_cancel_left₀ _ hn'.ne']
  exact ⟨s, div_pos (Real.exp_pos _) hπ, hvalue ▸ lt_add_of_pos_right M zero_lt_one⟩

/-- **Maximum-likelihood variance estimate.** The estimate
`σ̂² = (1 / (4n)) ∑_i (y_{i1} - y_{i2})²`. -/
noncomputable def mleVariance {n : ℕ} (y : Fin n → Fin 2 → ℝ) : ℝ :=
  (∑ i, (y i 0 - y i 1) ^ 2) / (4 * n)

/-- **The joint maximum-likelihood estimate.** For real pairs
`y i 0, y i 1`, `i < n`, with `∑_i (y_{i1} - y_{i2})² > 0`, the log-likelihood over pair means
`α ∈ ℝⁿ` and variance `s > 0` is maximized exactly at `α̂_i = (y_{i1} + y_{i2}) / 2` and
`s = σ̂² = (1 / (4n)) ∑_i (y_{i1} - y_{i2})²`: for every `α` and every `s > 0` the log-likelihood
is at most its value there, with equality only when `α = α̂` and `s = σ̂²`.

Sources: J. Neyman and E. L. Scott, "Consistent estimates based on partially consistent
observations", Econometrica 16 (1948) 1–32; the characterization is derived. -/
theorem logLik_max {n : ℕ} (y : Fin n → Fin 2 → ℝ)
    (hd : 0 < ∑ i, (y i 0 - y i 1) ^ 2) (α : Fin n → ℝ) (s : ℝ) (hs : 0 < s) :
    logLik y α s ≤ logLik y (fun i => (y i 0 + y i 1) / 2) (mleVariance y) ∧
      (logLik y α s = logLik y (fun i => (y i 0 + y i 1) / 2) (mleVariance y) ↔
        α = (fun i => (y i 0 + y i 1) / 2) ∧ s = mleVariance y) := by
  let m : Fin n → ℝ := fun i => (y i 0 + y i 1) / 2
  let v := mleVariance y
  let t := v / s
  have hn : 0 < n := by
    by_contra! hn
    have h : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    simp at hd
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : 0 < 4 * (n : ℝ) := mul_pos (by norm_num) hn'
  have hv : 0 < v := div_pos hd hden
  have ht : 0 < t := div_pos hv hs
  have hsum : (∑ i, (y i 0 - y i 1) ^ 2) = 4 * (n : ℝ) * v := by
    calc
      _ = v * (4 * (n : ℝ)) := ((eq_div_iff hden.ne').mp (show v = _ from rfl)).symm
      _ = _ := mul_comm _ _
  -- Complete the square in each pair mean before summing over the pairs.
  have hprofile (a : Fin n → ℝ) (u : ℝ) (hu : 0 < u) :
      logLik y a u = -(n : ℝ) * Real.log (2 * Real.pi * u) - (n : ℝ) * (v / u) -
        (∑ i, (a i - m i) ^ 2) / u := by
    calc
      logLik y a u = ∑ i, (-Real.log (2 * Real.pi * u) - (y i 0 - y i 1) ^ 2 / (4 * u) -
          (a i - m i) ^ 2 / u) := by
        unfold logLik
        apply Finset.sum_congr rfl
        intro i _
        rw [Fin.sum_univ_two]
        dsimp [m]
        field_simp [hu.ne']
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_neg, hsum]
        field_simp [hu.ne']
  have hπ : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hlog : Real.log (2 * Real.pi * v) - Real.log (2 * Real.pi * s) = Real.log t := by
    rw [← Real.log_div (mul_ne_zero hπ hv.ne') (mul_ne_zero hπ hs.ne')]
    congr 1
    dsimp [t]
    field_simp [hπ, hs.ne']
  have hgap : logLik y m v - logLik y α s =
      (n : ℝ) * (t - 1 - Real.log t) + (∑ i, (α i - m i) ^ 2) / s := by
    rw [hprofile m v hv, hprofile α s hs]
    simp only [div_self hv.ne', mul_one, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero, zero_div, sub_zero]
    calc
      _ = (n : ℝ) * (t - 1 - (Real.log (2 * Real.pi * v) - Real.log (2 * Real.pi * s))) +
          (∑ i, (α i - m i) ^ 2) / s := by
        dsimp [t]
        ring
      _ = _ := by rw [hlog]
  have hterm : 0 ≤ (n : ℝ) * (t - 1 - Real.log t) :=
    mul_nonneg hn'.le (sub_nonneg.mpr (Real.log_le_sub_one_of_pos ht))
  have hres : 0 ≤ (∑ i, (α i - m i) ^ 2) / s :=
    div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (α i - m i)) hs.le
  change logLik y α s ≤ logLik y m v ∧ (logLik y α s = logLik y m v ↔ α = m ∧ s = v)
  refine ⟨sub_nonneg.mp (by rw [hgap]; exact add_nonneg hterm hres), ?_⟩
  constructor
  · intro heq
    have hzero : (n : ℝ) * (t - 1 - Real.log t) + (∑ i, (α i - m i) ^ 2) / s = 0 := by
      rw [← hgap, heq, sub_self]
    have ht1 : t = 1 := by
      by_contra hne
      have hpos := mul_pos hn' (sub_pos.mpr (Real.log_lt_sub_one_of_pos ht hne))
      linarith
    have hsv : s = v := by
      have h := (div_eq_iff hs.ne').mp ht1
      simpa using h.symm
    have hres_zero : (∑ i, (α i - m i) ^ 2) / s = 0 := by linarith
    have hsquares : (∑ i, (α i - m i) ^ 2) = 0 := by
      simpa using (div_eq_iff hs.ne').mp hres_zero
    refine ⟨funext fun i => ?_, hsv⟩
    have hi : (α i - m i) ^ 2 ≤ ∑ j, (α j - m j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (α j - m j)) (Finset.mem_univ i)
    rw [hsquares] at hi
    have hi_zero : (α i - m i) ^ 2 = 0 := le_antisymm hi (sq_nonneg _)
    exact sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using hi_zero))
  · rintro ⟨rfl, rfl⟩
    rfl

section Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

/-- **Difference-based variance estimate.** The conditional (difference-based) estimate
`σ̃² = (1 / (2n)) ∑_i (y_{i1} - y_{i2})²`. -/
noncomputable def conditionalVariance {n : ℕ} (y : Fin n → Fin 2 → ℝ) : ℝ :=
  (∑ i, (y i 0 - y i 1) ^ 2) / (2 * n)

private lemma pairSqDiff_stats {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (α : ℕ → ℝ) (σsq : ℝ≥0) (hσ : 0 < σsq) (y : ℕ → Fin 2 → Ω → ℝ)
    (hind : iIndepFun (fun p : ℕ × Fin 2 => y p.1 p.2) μ)
    (hlaw : ∀ i t, μ.map (y i t) = gaussianReal (α i) σsq) :
    let X (i : ℕ) (ω : Ω) : ℝ := (y i 0 ω - y i 1 ω) ^ 2
    (∀ i, Integrable (X i) μ) ∧
      (∀ i, ∫ ω, X i ω ∂μ = 2 * (σsq : ℝ)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) atTop
        (𝓝 (2 * (σsq : ℝ)))) := by
  intro X
  have hmeas : ∀ i t, AEMeasurable (y i t) μ := by
    intro i t
    by_contra hnot
    have hdir := Measure.map_of_not_aemeasurable_of_ne_zero hnot (IsProbabilityMeasure.ne_zero μ)
    rw [hlaw i t] at hdir
    have h1 : gaussianReal (α i) σsq {Classical.ofNonempty} = 1 := by
      rw [hdir]
      simp
    have h0 : gaussianReal (α i) σsq {Classical.ofNonempty} = 0 := by
      have _ := nullSingletonClass_gaussianReal (μ := α i) hσ.ne'
      exact measure_singleton _
    simp [h0] at h1
  have hHasLaw : ∀ i t, HasLaw (y i t) (gaussianReal (α i) σsq) μ :=
    fun i t => ⟨hmeas i t, hlaw i t⟩
  let D (i : ℕ) (ω : Ω) : ℝ := y i 0 ω - y i 1 ω
  have hD_meas : ∀ i, AEMeasurable (D i) μ := fun i => (hmeas i 0).sub (hmeas i 1)
  have hX_meas : ∀ i, AEMeasurable (X i) μ := fun i => (hD_meas i).pow_const 2
  have hD_law : ∀ i, μ.map (D i) = gaussianReal 0 (σsq + σsq) := by
    intro i
    have h01 : IndepFun (y i 0) (y i 1) μ :=
      hind.indepFun (show (i, (0 : Fin 2)) ≠ (i, (1 : Fin 2)) by simp)
    have hneg_ind : IndepFun (y i 0) (fun ω => -y i 1 ω) μ :=
      h01.comp measurable_id measurable_neg
    have hneg_law : HasLaw (fun ω => -y i 1 ω) (gaussianReal (-α i) σsq) μ :=
      gaussianReal_neg (hHasLaw i 1)
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hneg_ind (hHasLaw i 0) hneg_law
    have hfun : (y i 0 + fun ω => -y i 1 ω) = D i := by
      funext ω
      exact (sub_eq_add_neg (y i 0 ω) (y i 1 ω)).symm
    rw [hfun, add_neg_cancel] at hadd
    exact hadd
  have hsq_int : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (σsq + σsq)) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hX_int : ∀ i, Integrable (X i) μ := by
    intro i
    have h1 : Integrable ((fun x : ℝ => x ^ 2) ∘ D i) μ := by
      refine (integrable_map_measure (by fun_prop) (hD_meas i)).mp ?_
      rw [hD_law i]
      exact hsq_int
    exact h1
  have hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 2 * (σsq : ℝ) := by
    intro i
    have h1 : ∫ ω, (D i ω) ^ 2 ∂μ = ∫ x, x ^ 2 ∂(μ.map (D i)) :=
      (integral_map (hD_meas i) (f := fun x : ℝ => x ^ 2) (by fun_prop)).symm
    have h2 : ∫ x, x ^ 2 ∂gaussianReal 0 (σsq + σsq) = ((σsq + σsq : ℝ≥0) : ℝ) := by
      have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := σsq + σsq)
      rw [variance_eq_integral aemeasurable_id', integral_id_gaussianReal] at hvar
      simpa using hvar
    rw [show (∫ ω, X i ω ∂μ) = ∫ ω, (D i ω) ^ 2 ∂μ from rfl, h1, hD_law i, h2]
    push_cast
    ring
  have hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ := by
    intro i
    refine ⟨hX_meas i, hX_meas 0, ?_⟩
    have hcomp (k : ℕ) : μ.map (X k) = (μ.map (D k)).map (fun x : ℝ => x ^ 2) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hD_meas k)]
      rfl
    rw [hcomp i, hcomp 0, hD_law i, hD_law 0]
  have hX_indep : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) X) := by
    intro i j hij
    let S : Finset (ℕ × Fin 2) := {(i, 0), (i, 1)}
    let T : Finset (ℕ × Fin 2) := {(j, 0), (j, 1)}
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro p hpS hpT
      simp only [S, T, Finset.mem_insert, Finset.mem_singleton] at hpS hpT
      rcases hpS with rfl | rfl <;> rcases hpT with h | h <;>
        exact hij (congrArg Prod.fst h)
    have hST := hind.indepFun_finset₀ S T hdisj (fun p => hmeas p.1 p.2)
    let fS : (S → ℝ) → ℝ := fun g =>
      (g ⟨(i, 0), by simp [S]⟩ - g ⟨(i, 1), by simp [S]⟩) ^ 2
    let fT : (T → ℝ) → ℝ := fun g =>
      (g ⟨(j, 0), by simp [T]⟩ - g ⟨(j, 1), by simp [T]⟩) ^ 2
    have hfS : Measurable fS := by fun_prop
    have hfT : Measurable fT := by fun_prop
    exact hST.comp hfS hfT
  have hslln := strong_law_ae_real X (hX_int 0) hX_indep hX_ident
  rw [hX_mean 0] at hslln
  exact ⟨hX_int, hX_mean, hslln⟩

/-- **Inconsistency of the maximum-likelihood variance.** Let `μ` be a
probability measure and `y i t`, `i ∈ ℕ`, `t ∈ {0, 1}`, independent real random variables with
`y i t` Gaussian of mean `α_i` (arbitrary reals) and variance `σ² > 0`. Then for every `n ≥ 1`, the
estimate `σ̂²_n` from the first `n` pairs has expectation `σ² / 2`, and `σ̂²_n → σ² / 2` almost
surely as `n → ∞`.

Sources: R. Koenker, lecture notes "Incidental parameters and dynamic bias in panel data", for the
expectation, stated there for general `T`; J. Neyman and E. L. Scott, "Consistent estimates based on
partially consistent observations", Econometrica 16 (1948) 1–32; the almost-sure limit is derived.
-/
theorem mleVariance_inconsistent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (α : ℕ → ℝ) (σsq : ℝ≥0) (hσ : 0 < σsq) (y : ℕ → Fin 2 → Ω → ℝ)
    (hind : iIndepFun (fun p : ℕ × Fin 2 => y p.1 p.2) μ)
    (hlaw : ∀ i t, μ.map (y i t) = gaussianReal (α i) σsq) :
    (∀ n : ℕ, 0 < n →
      ∫ ω, mleVariance (fun (i : Fin n) t => y i t ω) ∂μ = (σsq : ℝ) / 2) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => mleVariance (fun (i : Fin n) t => y i t ω)) atTop
        (𝓝 ((σsq : ℝ) / 2)) := by
  obtain ⟨hX_int, hX_mean, hslln⟩ := pairSqDiff_stats μ α σsq hσ y hind hlaw
  constructor
  · intro n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    unfold mleVariance
    dsimp only
    rw [integral_div,
      integral_finsetSum (s := Finset.univ)
        (f := fun (i : Fin n) ω => (y (i : ℕ) 0 ω - y (i : ℕ) 1 ω) ^ 2)
        (fun i _ => hX_int (i : ℕ))]
    simp_rw [hX_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hnR]
    ring
  · filter_upwards [hslln] with ω hω
    have hdiv := hω.div_const 4
    have hval : 2 * (σsq : ℝ) / 4 = (σsq : ℝ) / 2 := by ring
    rw [hval] at hdiv
    refine hdiv.congr fun n => ?_
    unfold mleVariance
    rw [Fin.sum_univ_eq_sum_range (fun i => (y i 0 ω - y i 1 ω) ^ 2), div_div, mul_comm (n : ℝ) 4]

/-- **Consistency of the conditional estimate.** Let `μ` be a probability
measure and `y i t`, `i ∈ ℕ`, `t ∈ {0, 1}`, independent real random variables with `y i t`
Gaussian of mean `α_i` (arbitrary reals) and variance `σ² > 0`. Then the difference-based estimate
`σ̃²_n = (1 / (2n)) ∑_{i < n} (y_{i1} - y_{i2})² = 2 σ̂²_n` converges to `σ²` almost surely.

Sources: J. Neyman and E. L. Scott, "Consistent estimates based on partially consistent
observations", Econometrica 16 (1948) 1–32; derived. -/
theorem conditionalVariance_consistent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (α : ℕ → ℝ) (σsq : ℝ≥0) (hσ : 0 < σsq)
    (y : ℕ → Fin 2 → Ω → ℝ) (hind : iIndepFun (fun p : ℕ × Fin 2 => y p.1 p.2) μ)
    (hlaw : ∀ i t, μ.map (y i t) = gaussianReal (α i) σsq) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => conditionalVariance (fun (i : Fin n) t => y i t ω)) atTop
      (𝓝 (σsq : ℝ)) := by
  obtain ⟨_, _, hslln⟩ := pairSqDiff_stats μ α σsq hσ y hind hlaw
  filter_upwards [hslln] with ω hω
  have hdiv := hω.div_const 2
  have hval : 2 * (σsq : ℝ) / 2 = (σsq : ℝ) := by ring
  rw [hval] at hdiv
  refine hdiv.congr fun n => ?_
  unfold conditionalVariance
  rw [Fin.sum_univ_eq_sum_range (fun i => (y i 0 ω - y i 1 ω) ^ 2), div_div, mul_comm (n : ℝ) 2]

end Asymptotics

end WantedExt.Probability.Statistics.NeymanScottWanted
