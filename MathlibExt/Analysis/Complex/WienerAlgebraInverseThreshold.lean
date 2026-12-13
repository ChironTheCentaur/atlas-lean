/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic

/-!
# Critical inverse-norm threshold in the analytic Wiener algebra `W₊`

This file proves Nikolski's theorem (1999) solving Hayman–Lingham Problem 5.42 (posed by
H. S. Shapiro): for `f(z) = ∑ aₙ zⁿ` in the analytic Wiener algebra `W₊` with `∑ |aₙ| ≤ 1` and
`|f(z)| ≥ δ > 0` on the open unit disc `𝔻`, the critical threshold `δ₁(W₊, 𝔻)` below which no
uniform bound on `‖f⁻¹‖_{W₊}` exists is exactly `1 / 2`.

## Proof outline

1. **Upper bound (`1 / 2 < δ → InverseBoundedBy δ (1 / (2 * δ - 1))`)**:
   Evaluating `|f(z)| ≥ δ` at `z = 0` yields `|a₀| ≥ δ > 1 / 2`, so `g(z) := 1 - f(z) / a₀` has
   `W₊`-norm `q = ∑_{n ≥ 1} |aₙ / a₀| ≤ (1 - |a₀|) / |a₀| < 1`. Expanding `(1 - g)⁻¹ = ∑ g^k` via
   Cauchy convolution powers `cauchyPow g k` yields explicit Taylor coefficients `cₙ` of `f⁻¹`
   with `‖c‖_{ℓ¹} ≤ |a₀|⁻¹ / (1 - q) ≤ 1 / (2δ - 1)`. Elementary power-series uniqueness on `𝔻`
   identifies `b = c`.
2. **Lower bound (`0 < δ < 1 / 2 → ¬ InverseBounded δ`)**:
   We build explicit polynomials `f(z) = (1 + t)⁻¹ (1 - t v(z))` with `‖f‖_{W₊} ≤ 1` and
   `|f(z)| ≥ δ` on `𝔻`, where `v(z) = K⁻¹ ∑_{j=0}^{K-1} u_m(z^{B^j})` averages `K` widely spaced
   base-`B` copies of a shifted Rudin–Shapiro polynomial `u_m(z) = 2⁻ᵐ z^{2ᵐ} P_m(z)`. The
   parallelogram law gives `‖u_m(z)‖ ≤ √(2 / 2ᵐ) ≤ 1 - 2δ` on `|z| ≤ 1`, ensuring `|f(z)| ≥ δ`
   for every `t ∈ (0, 1)`. For `B = R₀ 2^{m+1}`, there is zero base-`B` carry across all powers
   `v^r` with `r < R₀`, so the multilinear base-`B` digits extract exact factorial weights
   `t^r (K.descFactorial r / K^r)` in `f⁻¹`, driving `∑_{n < B^K} |bₙ|` arbitrarily large.

## References

* W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, 50th Anniversary Edition
  (2019), arXiv:1809.07200, Problem 5.42 (H. S. Shapiro).
* N. Nikolski, *In search of the invisible spectrum*, Ann. Inst. Fourier (Grenoble) 49 (1999),
  no. 6, 1925–1998, Theorem B, Section 2.3.1 & Subsection 3.3.
-/

@[expose] public section

namespace MathlibExt.Analysis.Complex.WienerAlgebraInverseThreshold

open _root_.Complex Filter Finset Topology
open scoped Nat

noncomputable section

/-- `M` bounds the inverse coefficients at level `δ`: whenever `f(z) = ∑ aₙ zⁿ` has
`∑ |aₙ| ≤ 1` and `|f(z)| ≥ δ` on the unit disc, the Taylor coefficients `bₙ` of `1 / f`
satisfy `∑ |bₙ| ≤ M` (stated for all partial sums). -/
def InverseBoundedBy (δ M : ℝ) : Prop :=
  ∀ a b : ℕ → ℂ, Summable (fun n => ‖a n‖) → ∑' n, ‖a n‖ ≤ 1 →
    (∀ z ∈ Metric.ball (0 : ℂ) 1, δ ≤ ‖∑' n, a n * z ^ n‖) →
    (∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n => b n * z ^ n) (∑' n, a n * z ^ n)⁻¹) →
    ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖b n‖ ≤ M

/-- `∑ |bₙ|` can be bounded uniformly in terms of `δ`. -/
def InverseBounded (δ : ℝ) : Prop :=
  ∃ M : ℝ, InverseBoundedBy δ M

/-- The critical inverse-norm threshold in the analytic Wiener algebra `W₊` is `1 / 2`. -/
def criticalDeltaIsOneHalf : Prop :=
  sInf {δ : ℝ | 0 < δ ∧ InverseBounded δ} = 1 / 2

/-! ### 1. Cauchy convolution powers and power-series uniqueness -/

/-- `k`-fold Cauchy convolution power of a sequence `g : ℕ → ℂ`. -/
def cauchyPow (g : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => ∑ i ∈ Finset.range (n + 1), cauchyPow g k i * g (n - i)

lemma cauchyPow_zero (g : ℕ → ℂ) (n : ℕ) :
    cauchyPow g 0 n = if n = 0 then 1 else 0 := rfl

lemma cauchyPow_succ (g : ℕ → ℂ) (k n : ℕ) :
    cauchyPow g (k + 1) n = ∑ i ∈ Finset.range (n + 1), cauchyPow g k i * g (n - i) := rfl

lemma cauchyPow_eq_zero_of_lt {g : ℕ → ℂ} (hg0 : g 0 = 0) :
    ∀ {k n : ℕ}, n < k → cauchyPow g k n = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, n, h => by
    rw [cauchyPow_succ]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hin : i = n
    · subst hin; simp [hg0]
    · have hik : i < k := by omega
      rw [cauchyPow_eq_zero_of_lt hg0 hik, zero_mul]

lemma summable_norm_cauchyPow_and_tsum_le {g : ℕ → ℂ} (hg : Summable (fun n => ‖g n‖)) :
    ∀ k : ℕ, Summable (fun n => ‖cauchyPow g k n‖) ∧
      ∑' n, ‖cauchyPow g k n‖ ≤ (∑' n, ‖g n‖) ^ k
  | 0 => by
    have h0 : ∀ n : ℕ, ‖cauchyPow g 0 n‖ = if n = 0 then 1 else 0 := fun n => by
      by_cases hn : n = 0 <;> simp [cauchyPow_zero, hn]
    simp_rw [h0]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn => by
      simp [Finset.mem_singleton.not.mp hn], ?_⟩
    rw [tsum_ite_eq, pow_zero]
  | k + 1 => by
    obtain ⟨ihs, iht⟩ := summable_norm_cauchyPow_and_tsum_le hg k
    have hg_nn : 0 ≤ ∑' n, ‖g n‖ := tsum_nonneg fun _ => norm_nonneg _
    have hbd : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, ‖cauchyPow g (k + 1) n‖ ≤ (∑' n, ‖g n‖) ^ (k + 1) := by
      intro N
      let S : Finset (Σ _n : ℕ, ℕ) := (Finset.range N).sigma fun n => Finset.range (n + 1)
      let φ : (Σ _n : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
      have hinj : ∀ a ∈ S, ∀ b ∈ S, φ a = φ b → a = b := by
        rintro ⟨n₁, i₁⟩ h₁ ⟨n₂, i₂⟩ h₂ hφ
        simp only [S, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
        simp only [φ, Prod.mk.injEq] at hφ
        have hn : n₁ = n₂ := by omega
        subst hn
        have hi : i₁ = i₂ := hφ.1
        subst hi
        rfl
      have hsub : S.image φ ⊆ Finset.range N ×ˢ Finset.range N := by
        intro q hq
        obtain ⟨⟨n, i⟩, hni, rfl⟩ := Finset.mem_image.mp hq
        simp only [S, Finset.mem_sigma, Finset.mem_range] at hni
        simp only [φ, Finset.mem_product, Finset.mem_range]
        omega
      calc ∑ n ∈ Finset.range N, ‖cauchyPow g (k + 1) n‖
          ≤ ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1),
              ‖cauchyPow g k i‖ * ‖g (n - i)‖ := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [cauchyPow_succ]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_mul _ _).le)
        _ = ∑ p ∈ S, ‖cauchyPow g k p.2‖ * ‖g (p.1 - p.2)‖ := by rw [Finset.sum_sigma]
        _ = ∑ q ∈ S.image φ, ‖cauchyPow g k q.1‖ * ‖g q.2‖ :=
            (Finset.sum_image (f := fun q : ℕ × ℕ => ‖cauchyPow g k q.1‖ * ‖g q.2‖) hinj).symm
        _ ≤ ∑ q ∈ Finset.range N ×ˢ Finset.range N, ‖cauchyPow g k q.1‖ * ‖g q.2‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (∑ i ∈ Finset.range N, ‖cauchyPow g k i‖) * (∑ j ∈ Finset.range N, ‖g j‖) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            simpa using (Finset.mul_sum (Finset.range N) (fun j => ‖g j‖) ‖cauchyPow g k i‖).symm
        _ ≤ (∑' i, ‖cauchyPow g k i‖) * (∑' j, ‖g j‖) :=
            mul_le_mul (ihs.sum_le_tsum _ fun _ _ => norm_nonneg _)
              (hg.sum_le_tsum _ fun _ _ => norm_nonneg _)
              (Finset.sum_nonneg fun _ _ => norm_nonneg _)
              (tsum_nonneg fun _ => norm_nonneg _)
        _ ≤ (∑' n, ‖g n‖) ^ k * (∑' n, ‖g n‖) := mul_le_mul_of_nonneg_right iht hg_nn
        _ = (∑' n, ‖g n‖) ^ (k + 1) := (pow_succ _ _).symm
    have hsum := summable_of_sum_range_le (fun _ => norm_nonneg _) hbd
    exact ⟨hsum, hsum.tsum_le_of_sum_range_le hbd⟩

lemma hasSum_cauchyPow_mul_pow {g : ℕ → ℂ} (hg : Summable (fun n => ‖g n‖))
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∀ k : ℕ, HasSum (fun n => cauchyPow g k n * z ^ n) ((∑' n, g n * z ^ n) ^ k)
  | 0 => by
    rw [pow_zero]
    have heq : (fun n : ℕ => cauchyPow g 0 n * z ^ n) = fun n => if n = 0 then (1 : ℂ) else 0 := by
      funext n
      by_cases hn : n = 0 <;> simp [cauchyPow_zero, hn]
    rw [heq]
    exact hasSum_ite_eq 0 (1 : ℂ)
  | k + 1 => by
    have ih := hasSum_cauchyPow_mul_pow hg hz k
    have hk_norm : Summable (fun n => ‖cauchyPow g k n‖) :=
      (summable_norm_cauchyPow_and_tsum_le hg k).1
    have hfn : Summable (fun n => ‖cauchyPow g k n * z ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)) hk_norm
    have hgn : Summable (fun n => ‖g n * z ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)) hg
    have hprod := hasSum_sum_range_mul_of_summable_norm hfn hgn
    rw [ih.tsum_eq, ← pow_succ] at hprod
    refine hprod.congr_fun fun n => ?_
    rw [cauchyPow_succ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc cauchyPow g k i * g (n - i) * z ^ n
        = (cauchyPow g k i * g (n - i)) * (z ^ i * z ^ (n - i)) := by
          rw [← pow_add, Nat.add_sub_of_le hi_le]
      _ = cauchyPow g k i * z ^ i * (g (n - i) * z ^ (n - i)) := by ring

/-- Elementary uniqueness of Taylor coefficients for power series converging on the open unit
disc: if `∑ dₙ zⁿ = 0` for every `‖z‖ < 1`, then `dₙ = 0` for all `n`. -/
theorem eq_zero_of_hasSum_pow_zero {d : ℕ → ℂ}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n => d n * z ^ n) 0) :
    ∀ n : ℕ, d n = 0 := by
  have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simp only [Metric.mem_ball, dist_zero_right]
    norm_num
  have hlim : Tendsto (fun k => ‖d k * (1 / 2 : ℂ) ^ k‖) atTop (𝓝 0) :=
    (h (1 / 2 : ℂ) hhalf).summable.tendsto_cofinite_zero.comp
      Nat.cofinite_eq_atTop.symm.le |>.norm.trans (by simp)
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖d k‖ * (1 / 2 : ℝ) ^ k ≤ C := by
    have hev : ∀ᶠ k in atTop, ‖d k * (1 / 2 : ℂ) ^ k‖ < 1 := by
      have := Metric.tendsto_atTop.1 hlim 1 zero_lt_one
      obtain ⟨K, hK⟩ := this
      refine eventually_atTop.2 ⟨K, fun k hk => ?_⟩
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hK k hk
    obtain ⟨K, hK⟩ := eventually_atTop.1 hev
    let C : ℝ := max 1 (∑ k ∈ Finset.range K, ‖d k‖ * (1 / 2 : ℝ) ^ k)
    refine ⟨C, le_trans zero_le_one (le_max_left _ _), fun k => ?_⟩
    by_cases hk : k < K
    · exact (Finset.single_le_sum (f := fun j => ‖d j‖ * (1 / 2 : ℝ) ^ j)
        (fun _ _ => by positivity) (Finset.mem_range.2 hk)).trans (le_max_right _ _)
    · have hk' : K ≤ k := Nat.le_of_not_lt hk
      have h1 := (hK k hk').le
      have hnorm : ‖d k * (1 / 2 : ℂ) ^ k‖ = ‖d k‖ * (1 / 2 : ℝ) ^ k := by
        rw [norm_mul, norm_pow]; norm_num
      rw [hnorm] at h1
      exact h1.trans (le_max_left _ _)
  obtain ⟨C, hC_nn, hC⟩ := hbound
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    suffices hle : ∀ ε : ℝ, 0 < ε → ‖d n‖ ≤ ε by
      have h0 : ‖d n‖ ≤ 0 := le_of_forall_pos_le_add fun ε hε => by simpa using hle ε hε
      exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    intro ε hε
    let r : ℝ := min (1 / 8 : ℝ) (ε / (4 * (C + 1) * (2 : ℝ) ^ n))
    have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
    have hr_le8 : r ≤ 1 / 8 := min_le_left _ _
    have hr_lt1 : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      linarith
    have hs := h (r : ℂ) (by simpa [Metric.mem_ball, dist_zero_right] using hr_lt1)
    have hsplit : ∑ k ∈ Finset.range (n + 1), d k * (r : ℂ) ^ k +
        ∑' j, d (j + (n + 1)) * (r : ℂ) ^ (j + (n + 1)) = 0 := by
      rw [hs.summable.sum_add_tsum_nat_add (n + 1), hs.tsum_eq]
    have hhead : ∑ k ∈ Finset.range (n + 1), d k * (r : ℂ) ^ k = d n * (r : ℂ) ^ n := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => by
        rw [ih k (Finset.mem_range.mp hk), zero_mul], zero_add]
    rw [hhead] at hsplit
    have hdn_eq : d n * (r : ℂ) ^ n = -∑' j, d (j + (n + 1)) * (r : ℂ) ^ (j + (n + 1)) :=
      eq_neg_of_add_eq_zero_left hsplit
    have h2r_lt1 : 2 * r < 1 := by linarith
    have hgeom : Summable (fun j : ℕ => (C * (2 : ℝ) ^ n * r ^ n * (2 * r)) * (2 * r) ^ j) :=
      (summable_geometric_of_lt_one (by positivity) h2r_lt1).mul_left _
    have hterm_le : ∀ j : ℕ, ‖d (j + (n + 1)) * (r : ℂ) ^ (j + (n + 1))‖ ≤
        (C * (2 : ℝ) ^ n * r ^ n * (2 * r)) * (2 * r) ^ j := by
      intro j
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have hCj := hC (j + (n + 1))
      have hpow_eq : r ^ (j + (n + 1)) =
          (1 / 2 : ℝ) ^ (j + (n + 1)) * ((2 : ℝ) ^ n * r ^ n * (2 * r) * (2 * r) ^ j) := by
        have h21 : ((1 / 2 : ℝ) * 2) = 1 := by norm_num
        calc r ^ (j + (n + 1))
            = ((1 / 2 : ℝ) * 2) ^ (j + (n + 1)) * r ^ (j + (n + 1)) := by rw [h21, one_pow, one_mul]
          _ = (1 / 2 : ℝ) ^ (j + (n + 1)) * ((2 : ℝ) ^ (j + (n + 1)) * r ^ (j + (n + 1))) := by
              rw [mul_pow, mul_assoc]
          _ = (1 / 2 : ℝ) ^ (j + (n + 1)) * ((2 : ℝ) ^ n * r ^ n * (2 * r) * (2 * r) ^ j) := by
              congr 1; simp only [pow_add, pow_one, mul_pow]; ring
      rw [hpow_eq, ← mul_assoc]
      calc ‖d (j + (n + 1))‖ * (1 / 2 : ℝ) ^ (j + (n + 1)) *
              ((2 : ℝ) ^ n * r ^ n * (2 * r) * (2 * r) ^ j)
          ≤ C * ((2 : ℝ) ^ n * r ^ n * (2 * r) * (2 * r) ^ j) :=
            mul_le_mul_of_nonneg_right hCj (by positivity)
        _ = (C * (2 : ℝ) ^ n * r ^ n * (2 * r)) * (2 * r) ^ j := by ring
    have htail_norm : Summable (fun j : ℕ => ‖d (j + (n + 1)) * (r : ℂ) ^ (j + (n + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom
    have hbound_rn : ‖d n‖ * r ^ n ≤ ε * r ^ n := by
      calc ‖d n‖ * r ^ n
          = ‖d n * (r : ℂ) ^ n‖ := by
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        _ = ‖∑' j, d (j + (n + 1)) * (r : ℂ) ^ (j + (n + 1))‖ := by rw [hdn_eq, norm_neg]
        _ ≤ ∑' j, ‖d (j + (n + 1)) * (r : ℂ) ^ (j + (n + 1))‖ :=
            norm_tsum_le_tsum_norm htail_norm
        _ ≤ ∑' j, (C * (2 : ℝ) ^ n * r ^ n * (2 * r)) * (2 * r) ^ j :=
            htail_norm.tsum_le_tsum hterm_le hgeom
        _ = (C * (2 : ℝ) ^ n * r ^ n * (2 * r)) * (1 - 2 * r)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h2r_lt1]
        _ ≤ (C * (2 : ℝ) ^ n * r ^ n * (2 * r)) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [inv_le_comm₀ (by linarith) (by norm_num)]
            linarith
        _ = (4 * C * (2 : ℝ) ^ n * r) * r ^ n := by ring
        _ ≤ ε * r ^ n := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hr_eps : r ≤ ε / (4 * (C + 1) * (2 : ℝ) ^ n) := min_le_right _ _
            have h4C : 4 * C * (2 : ℝ) ^ n ≤ 4 * (C + 1) * (2 : ℝ) ^ n := by
              have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
              nlinarith
            calc 4 * C * (2 : ℝ) ^ n * r
                ≤ 4 * (C + 1) * (2 : ℝ) ^ n * r := mul_le_mul_of_nonneg_right h4C hr_pos.le
              _ ≤ 4 * (C + 1) * (2 : ℝ) ^ n * (ε / (4 * (C + 1) * (2 : ℝ) ^ n)) :=
                  mul_le_mul_of_nonneg_left hr_eps (by positivity)
              _ = ε := mul_div_cancel₀ ε (by positivity)
    exact le_of_mul_le_mul_right hbound_rn (by positivity)

/-! ### 2. Upper bound: `1 / 2 < δ → InverseBoundedBy δ (1 / (2 * δ - 1))` -/

/-- **Nikolski's upper bound (`δ > 1 / 2`)**: if `1 / 2 < δ`, then every `f ∈ W₊` with
`‖f‖_{W₊} ≤ 1` and `|f(z)| ≥ δ` on `𝔻` has `‖f⁻¹‖_{W₊} ≤ 1 / (2δ - 1)`. -/
theorem inverseBoundedBy_of_half_lt {δ : ℝ} (hδ : 1 / 2 < δ) :
    InverseBoundedBy δ (1 / (2 * δ - 1)) := by
  intro a b ha ha1 hlow hinv N
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have ha0_ge : δ ≤ ‖a 0‖ := by
    have h0 := hlow 0 h0_mem
    have htsum0 : ∑' n : ℕ, a n * (0 : ℂ) ^ n = a 0 := by
      rw [tsum_eq_single 0 fun n hn => by simp [zero_pow hn]]
      simp
    rwa [htsum0] at h0
  have ha0_pos : 0 < ‖a 0‖ := by linarith
  have ha0_ne : a 0 ≠ 0 := norm_pos_iff.mp ha0_pos
  let g : ℕ → ℂ := fun n => if n = 0 then 0 else -(a n / a 0)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_norm_le : ∀ n : ℕ, ‖g n‖ ≤ ‖a 0‖⁻¹ * ‖a n‖ := fun n => by
    by_cases hn : n = 0
    · subst hn; simp only [g, ↓reduceIte, norm_zero]; positivity
    · simp [g, hn, div_eq_mul_inv, mul_comm]
  have hg_summ : Summable (fun n => ‖g n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg_norm_le (ha.mul_left _)
  set q : ℝ := ∑' n, ‖g n‖
  have hq_nn : 0 ≤ q := tsum_nonneg fun _ => norm_nonneg _
  have hq_eq : q = ‖a 0‖⁻¹ * ∑' n, ‖a (n + 1)‖ := by
    change ∑' n, ‖g n‖ = _
    rw [hg_summ.tsum_eq_zero_add, hg0, norm_zero, zero_add]
    have hterm : (fun n : ℕ => ‖g (n + 1)‖) = fun n => ‖a 0‖⁻¹ * ‖a (n + 1)‖ := by
      funext n
      simp [g, div_eq_mul_inv, mul_comm]
    rw [hterm, tsum_mul_left]
  have htail_le : ∑' n, ‖a (n + 1)‖ ≤ 1 - ‖a 0‖ := by
    have hsplit := ha.tsum_eq_zero_add
    linarith
  have h1q_ge : (2 * δ - 1) / ‖a 0‖ ≤ 1 - q := by
    have hq_le : q ≤ (1 - ‖a 0‖) / ‖a 0‖ := by
      rw [hq_eq, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left htail_le (by positivity)
    have hdiff : (2 * ‖a 0‖ - 1) / ‖a 0‖ = 1 - (1 - ‖a 0‖) / ‖a 0‖ := by
      field_simp [ha0_pos.ne']
      ring
    have hmono : (2 * δ - 1) / ‖a 0‖ ≤ (2 * ‖a 0‖ - 1) / ‖a 0‖ :=
      div_le_div_of_nonneg_right (by linarith) ha0_pos.le
    linarith
  have h1q_pos : 0 < 1 - q := lt_of_lt_of_le (div_pos (by linarith) ha0_pos) h1q_ge
  have hq_lt1 : q < 1 := by linarith
  let c : ℕ → ℂ := fun n => (a 0)⁻¹ * ∑ k ∈ Finset.range (n + 1), cauchyPow g k n
  -- Show `HasSum (fun n => c n * z ^ n) (∑' n, a n * z ^ n)⁻¹` on `ball 0 1`.
  have hc_hasSum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n => c n * z ^ n) (∑' n, a n * z ^ n)⁻¹ := by
    intro z hz
    have hz_le1 : ‖z‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < 1).le
    let w : ℂ := ∑' n, g n * z ^ n
    have hg_z_norm : Summable (fun n => ‖g n * z ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz_le1)) hg_summ
    have hw_lt1 : ‖w‖ < 1 := by
      calc ‖w‖ ≤ ∑' n, ‖g n * z ^ n‖ := norm_tsum_le_tsum_norm hg_z_norm
        _ ≤ ∑' n, ‖g n‖ := hg_z_norm.tsum_le_tsum (fun n => by
            rw [norm_mul, norm_pow]
            exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz_le1))
            hg_summ
        _ = q := rfl
        _ < 1 := hq_lt1
    have hfz_eq : ∑' n, a n * z ^ n = a 0 * (1 - w) := by
      have ha_z_norm : Summable (fun n => ‖a n * z ^ n‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz_le1)) ha
      have ha_split := ha_z_norm.of_norm.tsum_eq_zero_add
      have hg_split := hg_z_norm.of_norm.tsum_eq_zero_add
      have hmul : a 0 * w = -∑' n, a (n + 1) * z ^ (n + 1) := by
        change a 0 * ∑' n, g n * z ^ n = _
        rw [hg_split, hg0, zero_mul, zero_add, ← tsum_mul_left]
        have hterm : (fun n : ℕ => a 0 * (g (n + 1) * z ^ (n + 1))) =
            fun n => -(a (n + 1) * z ^ (n + 1)) := by
          funext n
          simp only [g, Nat.succ_ne_zero, ↓reduceIte, neg_mul, mul_neg]
          congr 1
          field_simp [ha0_ne]
        rw [hterm, tsum_neg]
      rw [ha_split, pow_zero, mul_one, mul_sub, mul_one, hmul, sub_neg_eq_add]
    let F : ℕ × ℕ → ℂ := fun p => (a 0)⁻¹ * (cauchyPow g p.1 p.2 * z ^ p.2)
    have hF_norm_row : ∀ k : ℕ, Summable (fun n => ‖F (k, n)‖) ∧
        ∑' n, ‖F (k, n)‖ ≤ ‖a 0‖⁻¹ * q ^ k := by
      intro k
      obtain ⟨hks, hkt⟩ := summable_norm_cauchyPow_and_tsum_le hg_summ k
      have hle : ∀ n, ‖F (k, n)‖ ≤ ‖a 0‖⁻¹ * ‖cauchyPow g k n‖ := fun n => by
        simp only [F, norm_mul, norm_inv, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz_le1))
          (by positivity)
      have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (hks.mul_left _)
      refine ⟨hs, (hs.tsum_le_tsum hle (hks.mul_left _)).trans ?_⟩
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hkt (by positivity)
    have hF_norm : Summable (fun p : ℕ × ℕ => ‖F p‖) := by
      refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
        ⟨fun k => (hF_norm_row k).1, ?_⟩
      refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
        (fun k => (hF_norm_row k).2) ?_
      exact (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left _
    have hF : Summable F := hF_norm.of_norm
    have hS_eq : ∑' p, F p = (∑' n, a n * z ^ n)⁻¹ := by
      have h1 : HasSum (fun k : ℕ => (a 0)⁻¹ * w ^ k) (∑' p, F p) :=
        hF.hasSum.prod_fiberwise fun k =>
          (hasSum_cauchyPow_mul_pow hg_summ hz_le1 k).mul_left (a 0)⁻¹
      have h2 : HasSum (fun k : ℕ => (a 0)⁻¹ * w ^ k) ((a 0)⁻¹ * (1 - w)⁻¹) :=
        (hasSum_geometric_of_norm_lt_one hw_lt1).mul_left (a 0)⁻¹
      rw [h1.unique h2, hfz_eq, mul_inv, mul_comm]
    have hswap : HasSum (fun p : ℕ × ℕ => F p.swap) (∑' p, F p) :=
      (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hF.hasSum
    rw [hS_eq] at hswap
    refine hswap.prod_fiberwise fun n => ?_
    have hfin : HasSum (fun k : ℕ => F (k, n)) (∑ k ∈ Finset.range (n + 1), F (k, n)) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by
        have hlt : n < k := Nat.not_lt.mp (by simpa [Finset.mem_range] using hk)
        simp [F, cauchyPow_eq_zero_of_lt hg0 hlt]
    have hsum_eq : ∑ k ∈ Finset.range (n + 1), F (k, n) = c n * z ^ n := by
      simp only [F, c, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rwa [hsum_eq] at hfin
  -- Deduce `b = c` by uniqueness of power series on `ball 0 1`.
  have hbc : ∀ n, b n = c n := by
    have hdiff : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n => (b n - c n) * z ^ n) 0 := by
      intro z hz
      have hsub := (hinv z hz).sub (hc_hasSum z hz)
      rw [sub_self] at hsub
      exact hsub.congr_fun fun n => by ring
    intro n
    exact sub_eq_zero.mp (eq_zero_of_hasSum_pow_zero hdiff n)
  -- Bound the partial sums of `‖c n‖`.
  calc ∑ n ∈ Finset.range N, ‖b n‖
      = ∑ n ∈ Finset.range N, ‖c n‖ := Finset.sum_congr rfl fun n _ => by rw [hbc n]
    _ ≤ ∑ n ∈ Finset.range N, ‖a 0‖⁻¹ * ∑ k ∈ Finset.range (n + 1), ‖cauchyPow g k n‖ := by
        refine Finset.sum_le_sum fun n _ => ?_
        simp only [c, norm_mul, norm_inv]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ n ∈ Finset.range N, ‖a 0‖⁻¹ * ∑ k ∈ Finset.range N, ‖cauchyPow g k n‖ := by
        refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsub : Finset.range (n + 1) ⊆ Finset.range N :=
          Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hn))
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
    _ = ‖a 0‖⁻¹ * ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N, ‖cauchyPow g k n‖ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ‖a 0‖⁻¹ * ∑ k ∈ Finset.range N, q ^ k := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
        obtain ⟨hks, hkt⟩ := summable_norm_cauchyPow_and_tsum_le hg_summ k
        exact (hks.sum_le_tsum _ fun _ _ => norm_nonneg _).trans hkt
    _ ≤ ‖a 0‖⁻¹ * (1 - q)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hg_geom := summable_geometric_of_lt_one hq_nn hq_lt1
        rw [← tsum_geometric_of_lt_one hq_nn hq_lt1]
        exact hg_geom.sum_le_tsum _ fun _ _ => pow_nonneg hq_nn _
    _ ≤ ‖a 0‖⁻¹ * ((2 * δ - 1) / ‖a 0‖)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (inv_anti₀ (div_pos (by linarith) ha0_pos) h1q_ge) (by positivity)
    _ = 1 / (2 * δ - 1) := by
        field_simp [ha0_pos.ne', (show 2 * δ - 1 ≠ 0 by linarith)]

/-! ### 3. Rudin–Shapiro polynomials and base-`B` uniqueness -/

/-- Paired Rudin–Shapiro sequences `(P_m, Q_m)`, supported on `[0, 2^m)` with `±1` entries. -/
def rsPQ : ℕ → ℕ → ℝ × ℝ
  | 0, n => if n = 0 then (1, 1) else (0, 0)
  | m + 1, n =>
    let p := (rsPQ m n).1
    let q := if 2 ^ m ≤ n then (rsPQ m (n - 2 ^ m)).2 else 0
    (p + q, p - q)

/-- First Rudin–Shapiro sequence `P_m`, supported on `[0, 2^m)` with `±1` coefficients. -/
def rsP (m n : ℕ) : ℝ := (rsPQ m n).1

/-- Companion Rudin–Shapiro sequence `Q_m`, supported on `[0, 2^m)` with `±1` coefficients. -/
def rsQ (m n : ℕ) : ℝ := (rsPQ m n).2

lemma rsPQ_eq_zero_of_ge : ∀ (m n : ℕ), 2 ^ m ≤ n → rsP m n = 0 ∧ rsQ m n = 0
  | 0, n, h => by
    have hn : n ≠ 0 := by omega
    simp [rsP, rsQ, rsPQ, hn]
  | m + 1, n, h => by
    have h1 : 2 ^ m ≤ n := by
      have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
      omega
    have h2 : 2 ^ m ≤ n - 2 ^ m := by
      rw [pow_succ] at h
      omega
    obtain ⟨hp1, _⟩ := rsPQ_eq_zero_of_ge m n h1
    obtain ⟨_, hq2⟩ := rsPQ_eq_zero_of_ge m (n - 2 ^ m) h2
    simp only [rsP, rsQ] at hp1 hq2 ⊢
    simp [rsPQ, hp1, h1, hq2]

lemma rsPQ_abs_eq_one : ∀ (m n : ℕ), n < 2 ^ m → |rsP m n| = 1 ∧ |rsQ m n| = 1
  | 0, n, h => by
    have hn : n = 0 := by omega
    subst hn
    simp [rsP, rsQ, rsPQ]
  | m + 1, n, h => by
    by_cases hlt : n < 2 ^ m
    · have hnot : ¬ (2 ^ m ≤ n) := by omega
      obtain ⟨hp, _⟩ := rsPQ_abs_eq_one m n hlt
      simp only [rsP, rsQ] at hp ⊢
      simp [rsPQ, hnot, hp]
    · have hge : 2 ^ m ≤ n := by omega
      have hsub : n - 2 ^ m < 2 ^ m := by
        rw [pow_succ] at h
        omega
      obtain ⟨hp0, _⟩ := rsPQ_eq_zero_of_ge m n hge
      obtain ⟨_, hq1⟩ := rsPQ_abs_eq_one m (n - 2 ^ m) hsub
      simp only [rsP, rsQ] at hp0 hq1 ⊢
      simp [rsPQ, hp0, hge, hq1]

lemma complex_parallelogram_sq (u v : ℂ) :
    ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

lemma rsPQ_eval_norm_sq_le (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∀ m : ℕ,
      ‖∑ n ∈ Finset.range (2 ^ m), (rsP m n : ℂ) * z ^ n‖ ^ 2 +
        ‖∑ n ∈ Finset.range (2 ^ m), (rsQ m n : ℂ) * z ^ n‖ ^ 2 ≤ (2 : ℝ) ^ (m + 1)
  | 0 => by
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, rsP, rsQ, rsPQ, ↓reduceIte,
      Complex.ofReal_one, one_mul, norm_one, one_pow, zero_add, pow_one]
    norm_num
  | m + 1 => by
    have ih := rsPQ_eval_norm_sq_le z hz m
    let u : ℂ := ∑ n ∈ Finset.range (2 ^ m), (rsP m n : ℂ) * z ^ n
    let v : ℂ := z ^ (2 ^ m) * ∑ n ∈ Finset.range (2 ^ m), (rsQ m n : ℂ) * z ^ n
    have hsplit : ∀ f : ℕ → ℂ,
        ∑ n ∈ Finset.range (2 ^ (m + 1)), f n =
          (∑ n ∈ Finset.range (2 ^ m), f n) +
            (∑ n ∈ Finset.range (2 ^ m), f (2 ^ m + n)) := fun f => by
      rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by rw [pow_succ]; ring, Finset.sum_range_add]
    have hP : ∑ n ∈ Finset.range (2 ^ (m + 1)), (rsP (m + 1) n : ℂ) * z ^ n = u + v := by
      rw [hsplit]
      have h1 : ∑ n ∈ Finset.range (2 ^ m), (rsP (m + 1) n : ℂ) * z ^ n = u := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hlt : n < 2 ^ m := Finset.mem_range.mp hn
        have hnot : ¬ (2 ^ m ≤ n) := by omega
        simp [rsP, rsPQ, hnot]
      have h2 : ∑ n ∈ Finset.range (2 ^ m),
          (rsP (m + 1) (2 ^ m + n) : ℂ) * z ^ (2 ^ m + n) = v := by
        simp only [v, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hge : 2 ^ m ≤ 2 ^ m + n := Nat.le_add_right _ _
        obtain ⟨hp0, _⟩ := rsPQ_eq_zero_of_ge m (2 ^ m + n) hge
        simp only [rsP] at hp0 ⊢
        simp only [rsPQ, hp0, hge, ↓reduceIte, zero_add, Nat.add_sub_cancel_left, pow_add, rsQ]
        ring
      rw [h1, h2]
    have hQ : ∑ n ∈ Finset.range (2 ^ (m + 1)), (rsQ (m + 1) n : ℂ) * z ^ n = u - v := by
      rw [hsplit]
      have h1 : ∑ n ∈ Finset.range (2 ^ m), (rsQ (m + 1) n : ℂ) * z ^ n = u := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hlt : n < 2 ^ m := Finset.mem_range.mp hn
        have hnot : ¬ (2 ^ m ≤ n) := by omega
        simp [rsP, rsQ, rsPQ, hnot]
      have h2 : ∑ n ∈ Finset.range (2 ^ m),
          (rsQ (m + 1) (2 ^ m + n) : ℂ) * z ^ (2 ^ m + n) = -v := by
        simp only [v, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hge : 2 ^ m ≤ 2 ^ m + n := Nat.le_add_right _ _
        obtain ⟨hp0, _⟩ := rsPQ_eq_zero_of_ge m (2 ^ m + n) hge
        simp only [rsP] at hp0
        simp only [rsQ, rsPQ, hp0, hge, ↓reduceIte, zero_sub, Nat.add_sub_cancel_left,
          Complex.ofReal_neg, pow_add]
        ring
      rw [h1, h2, sub_eq_add_neg]
    have hv_le : ‖v‖ ≤ ‖∑ n ∈ Finset.range (2 ^ m), (rsQ m n : ℂ) * z ^ n‖ := by
      simp only [v, norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
    rw [hP, hQ, complex_parallelogram_sq]
    have hv_sq : ‖v‖ ^ 2 ≤ ‖∑ n ∈ Finset.range (2 ^ m), (rsQ m n : ℂ) * z ^ n‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv_le 2
    calc 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)
        ≤ 2 * (‖u‖ ^ 2 + ‖∑ n ∈ Finset.range (2 ^ m), (rsQ m n : ℂ) * z ^ n‖ ^ 2) := by linarith
      _ ≤ 2 * (2 : ℝ) ^ (m + 1) := by linarith
      _ = (2 : ℝ) ^ (m + 2) := by rw [pow_succ]; ring

/-- Uniqueness of base-`B` digits for finite sums `∑_{j < K} D j * B ^ j`. -/
lemma baseB_digits_unique {B : ℕ} (hB : 0 < B) :
    ∀ (K : ℕ) (D₁ D₂ : ℕ → ℕ),
      (∀ j < K, D₁ j < B) → (∀ j < K, D₂ j < B) →
      (∑ j ∈ Finset.range K, D₁ j * B ^ j = ∑ j ∈ Finset.range K, D₂ j * B ^ j) →
      ∀ j < K, D₁ j = D₂ j
  | 0, _, _, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | K + 1, D₁, D₂, h1, h2, heq, j, hj => by
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at heq
    simp only [pow_zero, mul_one] at heq
    have hfac : ∀ D : ℕ → ℕ,
        ∑ x ∈ Finset.range K, D (x + 1) * B ^ (x + 1) =
          B * ∑ x ∈ Finset.range K, D (x + 1) * B ^ x := fun D => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_succ]; ring
    rw [hfac D₁, hfac D₂] at heq
    have h0 : D₁ 0 = D₂ 0 := by
      have hmod := congrArg (· % B) heq
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (h1 0 (Nat.succ_pos _)),
        Nat.mod_eq_of_lt (h2 0 (Nat.succ_pos _))] at hmod
      exact hmod
    have hrest : ∑ x ∈ Finset.range K, D₁ (x + 1) * B ^ x =
        ∑ x ∈ Finset.range K, D₂ (x + 1) * B ^ x := by
      have hdiv : B * ∑ x ∈ Finset.range K, D₁ (x + 1) * B ^ x =
          B * ∑ x ∈ Finset.range K, D₂ (x + 1) * B ^ x := by omega
      exact Nat.eq_of_mul_eq_mul_left hB hdiv
    cases j with
    | zero => exact h0
    | succ j' =>
      exact baseB_digits_unique hB K (fun x => D₁ (x + 1)) (fun x => D₂ (x + 1))
        (fun x hx => h1 (x + 1) (Nat.succ_lt_succ hx))
        (fun x hx => h2 (x + 1) (Nat.succ_lt_succ hx))
        hrest j' (Nat.lt_of_succ_lt_succ hj)

/-- Any base-`B` number with digits `< B` at positions `< K` is strictly less than `B ^ K`. -/
lemma baseB_sum_lt_pow {B : ℕ} (hB : 0 < B) :
    ∀ (K : ℕ) (D : ℕ → ℕ), (∀ j < K, D j < B) → ∑ j ∈ Finset.range K, D j * B ^ j < B ^ K
  | 0, _, _ => by simp
  | K + 1, D, hD => by
    rw [Finset.sum_range_succ]
    have ih := baseB_sum_lt_pow hB K D (fun j hj => hD j (Nat.lt_succ_of_lt hj))
    have hDK : D K + 1 ≤ B := hD K (Nat.lt_succ_self K)
    calc (∑ j ∈ Finset.range K, D j * B ^ j) + D K * B ^ K
        < B ^ K + D K * B ^ K := Nat.add_lt_add_right ih _
      _ = (D K + 1) * B ^ K := by ring
      _ ≤ B * B ^ K := Nat.mul_le_mul_right _ hDK
      _ = B ^ (K + 1) := by rw [pow_succ]; ring

/-- Elementary Weierstrass product bound: `∏_{i < r} (1 - a i) ≥ 1 - ∑_{i < r} a i`
for `a i ∈ [0, 1]`. -/
lemma prod_one_sub_ge_one_sub_sum (a : ℕ → ℝ) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    ∀ r : ℕ, 1 - ∑ i ∈ Finset.range r, a i ≤ ∏ i ∈ Finset.range r, (1 - a i)
  | 0 => by simp
  | r + 1 => by
    have ih := prod_one_sub_ge_one_sub_sum a ha0 ha1 r
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h1a : 0 ≤ 1 - a r := by linarith [ha1 r]
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range r, a i := Finset.sum_nonneg fun i _ => ha0 i
    calc 1 - ((∑ i ∈ Finset.range r, a i) + a r)
        ≤ (1 - ∑ i ∈ Finset.range r, a i) * (1 - a r) := by
          have : 0 ≤ (∑ i ∈ Finset.range r, a i) * a r := mul_nonneg hsum_nn (ha0 r)
          linarith
      _ ≤ (∏ i ∈ Finset.range r, (1 - a i)) * (1 - a r) :=
          mul_le_mul_of_nonneg_right ih h1a

/-! ### 4. Lower bound: `0 < δ < 1 / 2 → ¬ InverseBounded δ` -/

/-- Tuple expansion of the `r`-th Cauchy convolution power of a scaled base-`B` polynomial
`v(n) = K⁻¹ ∑_{j < K} ∑_{d ∈ I} [n = d * B^j] u(d)`. -/
private lemma cauchyPow_baseB_eq_sum_tuples (K B : ℕ) (I : Finset ℕ) (u : ℕ → ℂ)
    (v : ℕ → ℂ) (hv : ∀ n, v n = ((K : ℝ) : ℂ)⁻¹ *
      ∑ j ∈ Finset.range K, ∑ d ∈ I, if n = d * B ^ j then u d else 0) :
    ∀ (r n : ℕ), cauchyPow v r n =
      ((K : ℝ) : ℂ)⁻¹ ^ r *
        ∑ f : Fin r → Finset.range K, ∑ g : Fin r → I,
          if n = ∑ i : Fin r, (g i : ℕ) * B ^ (f i : ℕ) then ∏ i : Fin r, u (g i) else 0
  | 0, n => by
    simp only [cauchyPow_zero, pow_zero, one_mul, Finset.univ_unique, Finset.sum_singleton,
      Fin.sum_univ_zero, Fin.prod_univ_zero]
    rfl
  | r + 1, n => by
    rw [cauchyPow_succ]
    have ih := fun k => cauchyPow_baseB_eq_sum_tuples K B I u v hv r k
    simp_rw [ih, hv]
    -- Pull scalar factors out and swap sums over `k` inside.
    have hstep :
        ∑ k ∈ Finset.range (n + 1),
          (((K : ℝ) : ℂ)⁻¹ ^ r *
            ∑ f : Fin r → Finset.range K, ∑ g : Fin r → I,
              if k = ∑ i : Fin r, (g i : ℕ) * B ^ (f i : ℕ) then ∏ i : Fin r, u (g i) else 0) *
          (((K : ℝ) : ℂ)⁻¹ *
            ∑ j ∈ Finset.range K, ∑ d ∈ I, if n - k = d * B ^ j then u d else 0) =
        ((K : ℝ) : ℂ)⁻¹ ^ (r + 1) *
          ∑ f : Fin r → Finset.range K, ∑ g : Fin r → I,
            ∑ j : Finset.range K, ∑ d : I,
              if n = (∑ i : Fin r, (g i : ℕ) * B ^ (f i : ℕ)) + (d : ℕ) * B ^ (j : ℕ)
              then (∏ i : Fin r, u (g i)) * u d else 0 := by
      have hfactor : ∀ k : ℕ,
          (((K : ℝ) : ℂ)⁻¹ ^ r *
            ∑ f : Fin r → Finset.range K, ∑ g : Fin r → I,
              if k = ∑ i : Fin r, (g i : ℕ) * B ^ (f i : ℕ) then ∏ i : Fin r, u (g i) else 0) *
          (((K : ℝ) : ℂ)⁻¹ *
            ∑ j ∈ Finset.range K, ∑ d ∈ I, if n - k = d * B ^ j then u d else 0) =
          ((K : ℝ) : ℂ)⁻¹ ^ (r + 1) *
            ∑ f : Fin r → Finset.range K, ∑ g : Fin r → I,
              ∑ j : Finset.range K, ∑ d : I,
                (if k = ∑ i : Fin r, (g i : ℕ) * B ^ (f i : ℕ) then ∏ i : Fin r, u (g i) else 0) *
                (if n - k = (d : ℕ) * B ^ (j : ℕ) then u d else 0) := by
        intro k
        rw [show ((K : ℝ) : ℂ)⁻¹ ^ (r + 1) = ((K : ℝ) : ℂ)⁻¹ ^ r * ((K : ℝ) : ℂ)⁻¹ from
          pow_succ _ _]
        rw [← Finset.sum_coe_sort (Finset.range K)]
        simp_rw [← Finset.sum_coe_sort I]
        have h1 : ∀ (a b c d : ℂ), (a * b) * (c * d) = (a * c) * (b * d) := fun _ _ _ _ => by ring
        rw [h1]
        congr 1
        simp_rw [Finset.sum_mul, Finset.mul_sum]
      simp_rw [hfactor]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      set s : ℕ := ∑ i : Fin r, (g i : ℕ) * B ^ (f i : ℕ)
      by_cases hsn : n = s + (d : ℕ) * B ^ (j : ℕ)
      · have hs_lt : s ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
        rw [Finset.sum_eq_single s
          (fun k _ hks => by simp [hks]) (fun h => absurd hs_lt h)]
        simp [hsn]
      · rw [ite_eq_right hsn]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hks : k = s
        · subst hks
          have hne : n - s ≠ (d : ℕ) * B ^ (j : ℕ) := by omega
          simp [hne]
        · simp [hks]
    rw [hstep]
    congr 1
    -- Reindex `(f, j) ↦ Fin.snoc f j` and `(g, d) ↦ Fin.snoc g d`.
    let ef : (Fin r → Finset.range K) × Finset.range K ≃ (Fin (r + 1) → Finset.range K) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (Fin.init f, f (Fin.last r))
        left_inv := fun ⟨f, j⟩ => Prod.ext (by ext i; simp [Fin.init]) (by simp)
        right_inv := fun f => by
          ext i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp
          · simp [Fin.init] }
    let eg : (Fin r → I) × I ≃ (Fin (r + 1) → I) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun g => (Fin.init g, g (Fin.last r))
        left_inv := fun ⟨g, d⟩ => Prod.ext (by ext i; simp [Fin.init]) (by simp)
        right_inv := fun g => by
          ext i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp
          · simp [Fin.init] }
    have hreidx :
        ∑ f : Fin r → Finset.range K, ∑ g : Fin r → I,
          ∑ j : Finset.range K, ∑ d : I,
            (if n = (∑ i : Fin r, (g i : ℕ) * B ^ (f i : ℕ)) + (d : ℕ) * B ^ (j : ℕ)
            then (∏ i : Fin r, u (g i)) * u d else 0) =
        ∑ p : (Fin r → Finset.range K) × Finset.range K,
          ∑ q : (Fin r → I) × I,
            if n = ∑ i : Fin (r + 1), ((eg q i : ℕ)) * B ^ ((ef p i : ℕ))
            then ∏ i : Fin (r + 1), u (eg q i) else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun d _ => ?_
      have hsum_snoc :
          ∑ i : Fin (r + 1), ((eg (g, d) i : ℕ)) * B ^ ((ef (f, j) i : ℕ)) =
            (∑ i : Fin r, (g i : ℕ) * B ^ (f i : ℕ)) + (d : ℕ) * B ^ (j : ℕ) := by
        rw [Fin.sum_univ_castSucc]
        simp [ef, eg]
      have hprod_snoc :
          ∏ i : Fin (r + 1), u (eg (g, d) i) = (∏ i : Fin r, u (g i)) * u d := by
        rw [Fin.prod_univ_castSucc]
        simp [eg]
      rw [hsum_snoc, hprod_snoc]
    rw [hreidx]
    refine Fintype.sum_equiv ef _ _ fun p => ?_
    exact Fintype.sum_equiv eg _ _ fun q => rfl

/-- Exact multilinear extraction from `cauchyPow`: for `r < R₀`, `B = R₀ * 2^(m+1)`, and
`n = ∑ j ∈ S, d j * B ^ j` with `S ⊆ range K` and `d j ∈ [2^m, 2^(m+1))`, the `n`-th coefficient
of `v^r` vanishes if `r ≠ S.card` and equals `K⁻ʳ r! ∏_{j ∈ S} u(d j)` if `r = S.card`. -/
private lemma cauchyPow_baseB_encode {K m R₀ r : ℕ} (hr : r < R₀)
    (u : ℕ → ℂ) (v : ℕ → ℂ)
    (hv : ∀ n, v n = ((K : ℝ) : ℂ)⁻¹ *
      ∑ j ∈ Finset.range K, ∑ d ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
        if n = d * (R₀ * 2 ^ (m + 1)) ^ j then u d else 0)
    {S : Finset ℕ} (hS : S ⊆ Finset.range K)
    (d : ℕ → ℕ) (hd : ∀ j ∈ S, d j ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1))) :
    cauchyPow v r (∑ j ∈ S, d j * (R₀ * 2 ^ (m + 1)) ^ j) =
      if r = S.card then
        ((K : ℝ) : ℂ)⁻¹ ^ r * (r ! : ℂ) * ∏ j ∈ S, u (d j)
      else 0 := by
  classical
  set B : ℕ := R₀ * 2 ^ (m + 1)
  have hB_pos : 0 < B := Nat.mul_pos (Nat.pos_of_ne_zero (by omega)) (by positivity)
  set I : Finset ℕ := Finset.Ico (2 ^ m) (2 ^ (m + 1))
  set n : ℕ := ∑ j ∈ S, d j * B ^ j
  rw [cauchyPow_baseB_eq_sum_tuples K B I u v hv r n]
  -- Characterize which `(f, g)` produce the base-`B` number `n`.
  have hchar : ∀ (f : Fin r → Finset.range K) (g : Fin r → I),
      (n = ∑ i : Fin r, (g i : ℕ) * B ^ (f i : ℕ)) ↔
        (Function.Injective f ∧ (∀ i, (f i : ℕ) ∈ S) ∧ r = S.card ∧
          ∀ i, (g i : ℕ) = d (f i : ℕ)) := by
    intro f g
    let D : ℕ → ℕ := fun j =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin r => (f i : ℕ) = j), (g i : ℕ)
    let D' : ℕ → ℕ := fun j => if j ∈ S then d j else 0
    have hsum_D : ∑ i : Fin r, (g i : ℕ) * B ^ (f i : ℕ) =
        ∑ j ∈ Finset.range K, D j * B ^ j := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin r)))
        (t := Finset.range K) (g := fun i : Fin r => (f i : ℕ))
        (fun i _ => (f i).2) (fun i => (g i : ℕ) * B ^ (f i : ℕ))
      rw [← hfib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [D, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    have hsum_D' : n = ∑ j ∈ Finset.range K, D' j * B ^ j := by
      simp only [n, D', ite_mul, zero_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [Finset.mem_filter]
      exact ⟨fun hj => ⟨hS hj, hj⟩, fun h => h.2⟩
    have hD_lt : ∀ j < K, D j < B := by
      intro j _
      have hcard : (Finset.univ.filter (fun i : Fin r => (f i : ℕ) = j)).card ≤ r := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin r)) _
      have hle : D j ≤ r * 2 ^ (m + 1) := by
        calc D j ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin r => (f i : ℕ) = j), 2 ^ (m + 1) :=
              Finset.sum_le_sum fun i _ => le_of_lt (Finset.mem_Ico.mp (g i).2).2
          _ = (Finset.univ.filter (fun i : Fin r => (f i : ℕ) = j)).card * 2 ^ (m + 1) := by
              simp
          _ ≤ r * 2 ^ (m + 1) := Nat.mul_le_mul_right _ hcard
      exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_right hr (by positivity))
    have hD'_lt : ∀ j < K, D' j < B := by
      intro j _
      by_cases hj : j ∈ S
      · have hdj : d j < 2 ^ (m + 1) := (Finset.mem_Ico.mp (hd j hj)).2
        have hle : 2 ^ (m + 1) ≤ B := Nat.le_mul_of_pos_left _ (by omega)
        simp only [D', hj, ↓reduceIte]
        exact lt_of_lt_of_le hdj hle
      · simp only [D', hj, ↓reduceIte]
        exact hB_pos
    constructor
    · intro hEq
      have hDD : ∀ j < K, D j = D' j :=
        baseB_digits_unique hB_pos K D D' hD_lt hD'_lt (hsum_D'.symm.trans (hEq.trans hsum_D)).symm
      -- Count multiplicity `c j := #{i | f i = j}` at each `j < K`.
      have hmult : ∀ j ∈ Finset.range K,
          (Finset.univ.filter (fun i : Fin r => (f i : ℕ) = j)).card =
            if j ∈ S then 1 else 0 := by
        intro j hj
        have hjlt : j < K := Finset.mem_range.mp hj
        have hDj : D j = D' j := hDD j hjlt
        set F := Finset.univ.filter (fun i : Fin r => (f i : ℕ) = j)
        have hlow : F.card * 2 ^ m ≤ D j := by
          calc F.card * 2 ^ m = ∑ _i ∈ F, 2 ^ m := by simp
            _ ≤ ∑ i ∈ F, (g i : ℕ) :=
                Finset.sum_le_sum fun i _ => (Finset.mem_Ico.mp (g i).2).1
        by_cases hjS : j ∈ S
        · simp only [hjS, ↓reduceIte]
          simp only [D', hjS, ↓reduceIte] at hDj
          have hdj_ge : 2 ^ m ≤ d j := (Finset.mem_Ico.mp (hd j hjS)).1
          have hdj_lt : d j < 2 ^ (m + 1) := (Finset.mem_Ico.mp (hd j hjS)).2
          have hcard_pos : 0 < F.card := by
            by_contra hc0
            have hF0 : F = ∅ := Finset.card_eq_zero.mp (by omega)
            have hD0 : D j = 0 := by simp [D, F, hF0]
            have hpow_pos : 0 < 2 ^ m := by positivity
            omega
          have hcard_le1 : F.card ≤ 1 := by
            by_contra hge2
            have : 2 * 2 ^ m ≤ F.card * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
            rw [pow_succ] at hdj_lt
            omega
          omega
        · simp only [hjS, ↓reduceIte]
          simp only [D', hjS, ↓reduceIte] at hDj
          have hpow_pos : 0 < 2 ^ m := by positivity
          have : F.card * 2 ^ m = 0 := by omega
          exact (Nat.mul_eq_zero.mp this).resolve_right hpow_pos.ne'
      have hmemS : ∀ i : Fin r, (f i : ℕ) ∈ S := by
        intro i
        have hm := hmult (f i : ℕ) (f i).2
        have hpos : 0 < (Finset.univ.filter (fun i' : Fin r => (f i' : ℕ) = (f i : ℕ))).card :=
          Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hm
        omega
      have hinj : Function.Injective f := by
        intro i₁ i₂ h12
        have hm := hmult (f i₁ : ℕ) (f i₁).2
        simp only [hmemS i₁, ↓reduceIte] at hm
        have h1 : i₁ ∈ Finset.univ.filter (fun i : Fin r => (f i : ℕ) = (f i₁ : ℕ)) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
        have h2 : i₂ ∈ Finset.univ.filter (fun i : Fin r => (f i : ℕ) = (f i₁ : ℕ)) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, congrArg Subtype.val h12.symm⟩
        exact Finset.card_le_one.mp hm.le i₁ h1 i₂ h2
      have hcard_eq : r = S.card := by
        have h1 : r = ∑ j ∈ Finset.range K,
            (Finset.univ.filter (fun i : Fin r => (f i : ℕ) = j)).card := by
          have := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin r))
            (Finset.range K) (fun i => (f i : ℕ))
          have hfilt : (Finset.univ.filter fun i : Fin r => (f i : ℕ) ∈ Finset.range K) =
              Finset.univ := Finset.filter_true_of_mem fun i _ => (f i).2
          rw [hfilt, Finset.card_univ, Fintype.card_fin] at this
          exact this.symm
        rw [h1, Finset.sum_congr rfl fun j hj => hmult j hj, Finset.sum_ite_mem,
          Finset.inter_eq_right.mpr hS]
        simp
      have hg_eq : ∀ i : Fin r, (g i : ℕ) = d (f i : ℕ) := by
        intro i
        have hjlt : (f i : ℕ) < K := Finset.mem_range.mp (f i).2
        have hDj := hDD (f i : ℕ) hjlt
        simp only [D', hmemS i, ↓reduceIte] at hDj
        have hfilt : Finset.univ.filter (fun i' : Fin r => (f i' : ℕ) = (f i : ℕ)) = {i} := by
          ext i'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => hinj (Subtype.ext h), fun h => by rw [h]⟩
        have hDi : D (f i : ℕ) = (g i : ℕ) := by
          dsimp only [D]
          rw [hfilt, Finset.sum_singleton]
        rw [hDi] at hDj
        exact hDj
      exact ⟨hinj, hmemS, hcard_eq, hg_eq⟩
    · rintro ⟨hinj, hmemS, hcard_eq, hg_eq⟩
      rw [hsum_D, hsum_D']
      refine Finset.sum_congr rfl fun j hj => ?_
      congr 1
      by_cases hjS : j ∈ S
      · simp only [D', hjS, ↓reduceIte]
        -- Since `f` is injective into `S` and `r = S.card`, `f` hits every element of `S`.
        have hsurj : ∃ i : Fin r, (f i : ℕ) = j := by
          have himg : Finset.univ.image (fun i : Fin r => (f i : ℕ)) = S :=
            Finset.eq_of_subset_of_card_le
              (Finset.image_subset_iff.2 fun i _ => hmemS i)
              (by
                rw [Finset.card_image_of_injective _ (fun a b h => hinj (Subtype.ext h)),
                  Finset.card_univ, Fintype.card_fin, hcard_eq])
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (himg.symm ▸ hjS)
          exact ⟨i, hi⟩
        obtain ⟨i₀, hi₀⟩ := hsurj
        have hfilt : Finset.univ.filter (fun i : Fin r => (f i : ℕ) = j) = {i₀} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => hinj (Subtype.ext (h.trans hi₀.symm)), fun h => by rw [h, hi₀]⟩
        rw [show D j = (g i₀ : ℕ) by simp [D, hfilt], hg_eq i₀, hi₀]
      · simp only [D', hjS, ↓reduceIte]
        have hfilt : Finset.univ.filter (fun i : Fin r => (f i : ℕ) = j) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h
          exact hjS (h ▸ hmemS i)
        simp [D, hfilt]
  -- Evaluate the tuple sum using `hchar`.
  by_cases hrc : r = S.card
  · rw [ite_eq_left hrc, mul_assoc]
    congr 1
    let Good : Finset (Fin r → Finset.range K) :=
      Finset.univ.filter fun f => Function.Injective f ∧ ∀ i, (f i : ℕ) ∈ S
    have hinner : ∀ f : Fin r → Finset.range K,
        (∑ g : Fin r → I,
          if n = ∑ i : Fin r, (g i : ℕ) * B ^ (f i : ℕ) then ∏ i : Fin r, u (g i) else 0) =
        if f ∈ Good then ∏ j ∈ S, u (d j) else 0 := by
      intro f
      by_cases hf : f ∈ Good
      · simp only [hf, ↓reduceIte]
        obtain ⟨hinj, hmemS⟩ := (Finset.mem_filter.mp hf).2
        let g₀ : Fin r → I := fun i => ⟨d (f i : ℕ), hd (f i : ℕ) (hmemS i)⟩
        rw [Finset.sum_eq_single g₀]
        · have hcond : n = ∑ i : Fin r, (g₀ i : ℕ) * B ^ (f i : ℕ) :=
            (hchar f g₀).2 ⟨hinj, hmemS, hrc, fun _ => rfl⟩
          rw [ite_eq_left hcond]
          have himg : Finset.univ.image (fun i : Fin r => (f i : ℕ)) = S :=
            Finset.eq_of_subset_of_card_le
              (Finset.image_subset_iff.2 fun i _ => hmemS i)
              (by
                rw [Finset.card_image_of_injective _ (fun a b h => hinj (Subtype.ext h)),
                  Finset.card_univ, Fintype.card_fin, hrc])
          rw [← himg, Finset.prod_image fun a _ b _ h => hinj (Subtype.ext h)]
        · intro g _ hne
          have hnot : ¬ (n = ∑ i : Fin r, (g i : ℕ) * B ^ (f i : ℕ)) := by
            intro hEq
            have hge := (hchar f g).1 hEq |>.2.2.2
            exact hne (funext fun i => Subtype.ext (hge i))
          exact ite_eq_right hnot
        · intro h; exact absurd (Finset.mem_univ g₀) h
      · simp only [hf, ↓reduceIte]
        refine Finset.sum_eq_zero fun g _ => ?_
        have hnot : ¬ (n = ∑ i : Fin r, (g i : ℕ) * B ^ (f i : ℕ)) := by
          intro hEq
          obtain ⟨hinj, hmemS, -, -⟩ := (hchar f g).1 hEq
          exact hf (Finset.mem_filter.2 ⟨Finset.mem_univ _, hinj, hmemS⟩)
        exact ite_eq_right hnot
    simp_rw [hinner]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Count `Good.card = r!` via bijection with `Equiv.Perm (Fin r)`.
    have hcard_good : Good.card = r ! := by
      let eS : S ≃ Fin r := S.equivFinOfCardEq hrc.symm
      let φ : Equiv.Perm (Fin r) → (Fin r → Finset.range K) := fun σ i =>
        ⟨(eS.symm (σ i) : ℕ), hS (eS.symm (σ i)).2⟩
      have hφ_mem : ∀ σ : Equiv.Perm (Fin r), φ σ ∈ Good := fun σ => by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun i => (eS.symm (σ i)).2⟩
        intro i₁ i₂ h
        have h1 : (eS.symm (σ i₁) : ℕ) = (eS.symm (σ i₂) : ℕ) :=
          congrArg (Subtype.val : Finset.range K → ℕ) h
        exact σ.injective (eS.symm.injective (Subtype.ext h1))
      have hφ_inj : Function.Injective φ := by
        intro σ₁ σ₂ h
        exact Equiv.ext fun i => eS.symm.injective
          (Subtype.ext (congrArg (fun fn => (fn i : ℕ)) h))
      have hφ_surj : ∀ f ∈ Good, ∃ σ : Equiv.Perm (Fin r), φ σ = f := by
        intro f hf
        obtain ⟨hinj, hmemS⟩ := (Finset.mem_filter.mp hf).2
        let gfun : Fin r → Fin r := fun i => eS ⟨(f i : ℕ), hmemS i⟩
        have hginj : Function.Injective gfun := fun i₁ i₂ h =>
          hinj (Subtype.ext (congrArg (Subtype.val : S → ℕ) (eS.injective h)))
        let σ : Equiv.Perm (Fin r) :=
          Equiv.ofBijective gfun (Finite.injective_iff_bijective.1 hginj)
        refine ⟨σ, funext fun i => Subtype.ext ?_⟩
        simp [φ, σ, gfun]
      have himg : Finset.univ.image φ = Good := by
        ext f
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨σ, hσ⟩ => hσ ▸ hφ_mem σ, hφ_surj f⟩
      rw [← himg, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin]
    exact_mod_cast hcard_good
  · rw [ite_eq_right hrc]
    have hzero : ∀ f : Fin r → Finset.range K, ∀ g : Fin r → I,
        (if n = ∑ i : Fin r, (g i : ℕ) * B ^ (f i : ℕ) then ∏ i : Fin r, u (g i) else 0) = 0 := by
      intro f g
      refine ite_eq_right fun hEq => hrc ((hchar f g).1 hEq).2.2.1
    simp [hzero]

/-- Base-`B` encoding of pairs `(S, d)` with `S ⊆ range K` and `d : S → [2^m, 2^(m+1))` lands
in `range (B ^ K)` and is injective whenever `2^(m+1) ≤ B`. -/
private lemma nikolski_enc_lt_and_inj {K m B : ℕ} (hB_pos : 0 < B)
    (h2m1_le_B : 2 ^ (m + 1) ≤ B) :
    (∀ p : Σ S : Finset ℕ, (S → Finset.Ico (2 ^ m) (2 ^ (m + 1))),
      p.1 ⊆ Finset.range K →
        (∑ j : p.1, (p.2 j : ℕ) * B ^ (j : ℕ)) ∈ Finset.range (B ^ K)) ∧
    (∀ p₁ p₂ : Σ S : Finset ℕ, (S → Finset.Ico (2 ^ m) (2 ^ (m + 1))),
      p₁.1 ⊆ Finset.range K → p₂.1 ⊆ Finset.range K →
        (∑ j : p₁.1, (p₁.2 j : ℕ) * B ^ (j : ℕ)) =
          (∑ j : p₂.1, (p₂.2 j : ℕ) * B ^ (j : ℕ)) → p₁ = p₂) := by
  classical
  have hsum_eq : ∀ (S : Finset ℕ) (hS : S ⊆ Finset.range K)
      (d : S → Finset.Ico (2 ^ m) (2 ^ (m + 1))),
      (∑ j : S, (d j : ℕ) * B ^ (j : ℕ)) =
        ∑ j ∈ Finset.range K, (if hj : j ∈ S then (d ⟨j, hj⟩ : ℕ) else 0) * B ^ j := by
    intro S hS d
    have h1 : ∑ j ∈ Finset.range K, (if hj : j ∈ S then (d ⟨j, hj⟩ : ℕ) else 0) * B ^ j =
        ∑ j ∈ (Finset.range K).filter (· ∈ S),
          (if hj : j ∈ S then (d ⟨j, hj⟩ : ℕ) else 0) * B ^ j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ S <;> simp [hj]
    rw [h1, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun j _ => by simp [j.2]
  constructor
  · rintro ⟨S, d⟩ hS
    rw [Finset.mem_range, hsum_eq S hS d]
    refine baseB_sum_lt_pow hB_pos K _ fun j _ => ?_
    by_cases hj : j ∈ S
    · simp only [dite_eq_left hj]
      exact lt_of_lt_of_le (Finset.mem_Ico.mp (d ⟨j, hj⟩).2).2 h2m1_le_B
    · simp only [dite_eq_right hj]
      exact hB_pos
  · rintro ⟨S₁, d₁⟩ ⟨S₂, d₂⟩ hS₁ hS₂ hEq
    let D₁ : ℕ → ℕ := fun j => if hj : j ∈ S₁ then (d₁ ⟨j, hj⟩ : ℕ) else 0
    let D₂ : ℕ → ℕ := fun j => if hj : j ∈ S₂ then (d₂ ⟨j, hj⟩ : ℕ) else 0
    have hDD : ∀ j < K, D₁ j = D₂ j :=
      baseB_digits_unique hB_pos K D₁ D₂
        (fun j _ => by
          by_cases hj : j ∈ S₁
          · simp only [D₁, dite_eq_left hj]
            exact lt_of_lt_of_le (Finset.mem_Ico.mp (d₁ ⟨j, hj⟩).2).2 h2m1_le_B
          · simp only [D₁, dite_eq_right hj]; exact hB_pos)
        (fun j _ => by
          by_cases hj : j ∈ S₂
          · simp only [D₂, dite_eq_left hj]
            exact lt_of_lt_of_le (Finset.mem_Ico.mp (d₂ ⟨j, hj⟩).2).2 h2m1_le_B
          · simp only [D₂, dite_eq_right hj]; exact hB_pos)
        ((hsum_eq S₁ hS₁ d₁).symm.trans (hEq.trans (hsum_eq S₂ hS₂ d₂)))
    have hS_eq : S₁ = S₂ := by
      ext j
      constructor
      · intro hj
        have hjlt : j < K := Finset.mem_range.mp (hS₁ hj)
        have hpos : 0 < D₁ j := by
          simp only [D₁, dite_eq_left hj]
          exact lt_of_lt_of_le (by positivity) (Finset.mem_Ico.mp (d₁ ⟨j, hj⟩).2).1
        rw [hDD j hjlt] at hpos
        by_contra hnot
        simp only [D₂, dite_eq_right hnot] at hpos
        omega
      · intro hj
        have hjlt : j < K := Finset.mem_range.mp (hS₂ hj)
        have hpos : 0 < D₂ j := by
          simp only [D₂, dite_eq_left hj]
          exact lt_of_lt_of_le (by positivity) (Finset.mem_Ico.mp (d₂ ⟨j, hj⟩).2).1
        rw [← hDD j hjlt] at hpos
        by_contra hnot
        simp only [D₁, dite_eq_right hnot] at hpos
        omega
    subst hS_eq
    congr 1
    funext ⟨j, hj⟩
    have hjlt : j < K := Finset.mem_range.mp (hS₁ hj)
    have hdj := hDD j hjlt
    simp only [D₁, D₂, dite_eq_left hj] at hdj
    exact Subtype.ext hdj

/-- Lower bound `((L : ℝ) + 1) / 4` on the main multilinear sum over all subsets `S ⊆ range K`
with `|S| ≤ L` and digit assignments `d : S → [2^m, 2^(m+1))`. -/
private lemma nikolski_main_sum_ge {L K m : ℕ} {t : ℝ}
    (hK_pos : 0 < K) (hLK : L ≤ K) (hK_bound : (L : ℝ) ^ 2 / (K : ℝ) ≤ 1 / 2)
    (ht_pos : 0 < t) (ht_pow_ge : ∀ r ≤ L, (1 / 2 : ℝ) ≤ t ^ r) :
    ((L : ℝ) + 1) / 4 ≤
      ∑ p ∈ (((Finset.range K).powerset.filter fun S => S.card ≤ L).sigma fun S =>
          (Finset.univ : Finset (S → Finset.Ico (2 ^ m) (2 ^ (m + 1))))),
        t ^ p.1.card * ((K : ℝ)⁻¹ ^ p.1.card * (p.1.card ! : ℝ) *
          ((2 : ℝ) ^ m)⁻¹ ^ p.1.card) := by
  classical
  have hI_card : (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card = 2 ^ m := by
    simp only [Nat.card_Ico, pow_succ]
    omega
  simp only [Finset.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_coe, hI_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hsimp : ∀ S ∈ (Finset.range K).powerset.filter fun S => S.card ≤ L,
      ((2 : ℝ) ^ m) ^ S.card *
        (t ^ S.card * ((K : ℝ)⁻¹ ^ S.card * (S.card ! : ℝ) * ((2 : ℝ) ^ m)⁻¹ ^ S.card)) =
      t ^ S.card * ((K : ℝ)⁻¹ ^ S.card * (S.card ! : ℝ)) := by
    intro S _
    have hcancel : ((2 : ℝ) ^ m) ^ S.card * ((2 : ℝ) ^ m)⁻¹ ^ S.card = 1 := by
      rw [inv_pow]
      exact mul_inv_cancel₀ (by positivity)
    calc ((2 : ℝ) ^ m) ^ S.card *
            (t ^ S.card * ((K : ℝ)⁻¹ ^ S.card * (S.card ! : ℝ) * ((2 : ℝ) ^ m)⁻¹ ^ S.card))
        = (((2 : ℝ) ^ m) ^ S.card * ((2 : ℝ) ^ m)⁻¹ ^ S.card) *
            (t ^ S.card * ((K : ℝ)⁻¹ ^ S.card * (S.card ! : ℝ))) := by ring
      _ = t ^ S.card * ((K : ℝ)⁻¹ ^ S.card * (S.card ! : ℝ)) := by rw [hcancel, one_mul]
  rw [Finset.sum_congr rfl hsimp]
  -- Group by `r = S.card ∈ range (L + 1)`.
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.range K).powerset.filter fun S => S.card ≤ L)
    (t := Finset.range (L + 1)) (g := Finset.card)
    (fun S hS => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))
    (fun S => t ^ S.card * ((K : ℝ)⁻¹ ^ S.card * (S.card ! : ℝ)))
  rw [← hfib]
  have hge_term : ∀ r ∈ Finset.range (L + 1),
      (1 / 4 : ℝ) ≤ ∑ S ∈ ((Finset.range K).powerset.filter fun S => S.card ≤ L).filter
        (fun S => S.card = r),
          t ^ S.card * ((K : ℝ)⁻¹ ^ S.card * (S.card ! : ℝ)) := by
    intro r hr
    have hrL : r ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hfilt_eq :
        ((Finset.range K).powerset.filter fun S => S.card ≤ L).filter (fun S => S.card = r) =
          (Finset.range K).powersetCard r := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hrL⟩, h2⟩
    rw [hfilt_eq]
    have hconst : ∑ S ∈ (Finset.range K).powersetCard r,
        t ^ S.card * ((K : ℝ)⁻¹ ^ S.card * (S.card ! : ℝ)) =
        t ^ r * ((K.descFactorial r : ℝ) / (K : ℝ) ^ r) := by
      rw [Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2],
        Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, inv_pow, div_eq_inv_mul]
      ring
    rw [hconst]
    have hdesc : (1 / 2 : ℝ) ≤ (K.descFactorial r : ℝ) / (K : ℝ) ^ r := by
      have hprod_eq : (K.descFactorial r : ℝ) / (K : ℝ) ^ r =
          ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (K : ℝ)) := by
        have hdesc_prod : ∀ j : ℕ, K.descFactorial j = ∏ i ∈ Finset.range j, (K - i) := by
          intro j
          induction j with
          | zero => simp
          | succ j' ih =>
            rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← ih, mul_comm]
        rw [hdesc_prod r, Nat.cast_prod,
          show (K : ℝ) ^ r = ∏ _i ∈ Finset.range r, (K : ℝ) by simp, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hiK : i ≤ K := le_trans (le_of_lt (Finset.mem_range.mp hi)) (le_trans hrL hLK)
        rw [Nat.cast_sub hiK, sub_div, div_self (by positivity : (K : ℝ) ≠ 0)]
      rw [hprod_eq]
      have hbern' := prod_one_sub_ge_one_sub_sum (fun i => min ((i : ℝ) / (K : ℝ)) 1)
        (fun _ => le_min (by positivity) zero_le_one) (fun _ => min_le_right _ _) r
      have hmin_eq : ∀ i ∈ Finset.range r, min ((i : ℝ) / (K : ℝ)) 1 = (i : ℝ) / (K : ℝ) := by
        intro i hi
        have hiK : i ≤ K := le_trans (le_of_lt (Finset.mem_range.mp hi)) (le_trans hrL hLK)
        exact min_eq_left (div_le_one_of_le₀ (by exact_mod_cast hiK) (by positivity))
      rw [Finset.prod_congr rfl fun i hi => by rw [hmin_eq i hi],
        Finset.sum_congr rfl hmin_eq] at hbern'
      have hsum_le : ∑ i ∈ Finset.range r, (i : ℝ) / (K : ℝ) ≤ 1 / 2 := by
        calc ∑ i ∈ Finset.range r, (i : ℝ) / (K : ℝ)
            ≤ ∑ _i ∈ Finset.range r, (L : ℝ) / (K : ℝ) :=
              Finset.sum_le_sum fun i hi =>
                div_le_div_of_nonneg_right
                  (by exact_mod_cast le_trans (le_of_lt (Finset.mem_range.mp hi)) hrL)
                  (by positivity)
          _ = (r : ℝ) * ((L : ℝ) / (K : ℝ)) := by simp
          _ ≤ (L : ℝ) * ((L : ℝ) / (K : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hrL) (by positivity)
          _ = (L : ℝ) ^ 2 / (K : ℝ) := by ring
          _ ≤ 1 / 2 := hK_bound
      linarith
    calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ t ^ r * ((K.descFactorial r : ℝ) / (K : ℝ) ^ r) :=
          mul_le_mul (ht_pow_ge r hrL) hdesc (by norm_num) (pow_nonneg ht_pos.le _)
  calc ((L : ℝ) + 1) / 4
      = ∑ _r ∈ Finset.range (L + 1), (1 / 4 : ℝ) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ r ∈ Finset.range (L + 1),
          ∑ S ∈ ((Finset.range K).powerset.filter fun S => S.card ≤ L).filter
            (fun S => S.card = r),
            t ^ S.card * ((K : ℝ)⁻¹ ^ S.card * (S.card ! : ℝ)) :=
        Finset.sum_le_sum hge_term

/-- Lower bound on the partial Wiener norm of `b(n) = (1 + t) ∑_{r ≥ 0} t^r (v^r)_n` obtained
by isolating the distinct multilinear base-`B` indices and bounding the `r ≥ R₀` tail. -/
private lemma nikolski_lower_bound_partial_sum {L K m R₀ : ℕ} {t : ℝ}
    (hK_pos : 0 < K) (hLK : L ≤ K) (hK_bound : (L : ℝ) ^ 2 / (K : ℝ) ≤ 1 / 2)
    (hLR₀ : L < R₀) (ht_pos : 0 < t) (ht_lt1 : t < 1)
    (ht_pow_ge : ∀ r ≤ L, (1 / 2 : ℝ) ≤ t ^ r) (ht_tail_le1 : t ^ R₀ / (1 - t) ≤ 1)
    (u v b : ℕ → ℂ)
    (hu_norm : ∀ d ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖u d‖ = ((2 : ℝ) ^ m)⁻¹)
    (hv_eq : ∀ n, v n = ((K : ℝ) : ℂ)⁻¹ *
      ∑ j ∈ Finset.range K, ∑ d ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
        if n = d * (R₀ * 2 ^ (m + 1)) ^ j then u d else 0)
    (hb_eq : ∀ n, b n = ((1 + t : ℝ) : ℂ) * ∑' r : ℕ, (t : ℂ) ^ r * cauchyPow v r n)
    (hcp_norm : ∀ r : ℕ, Summable (fun n => ‖cauchyPow v r n‖) ∧
      ∑' n, ‖cauchyPow v r n‖ ≤ 1) :
    (1 + t) * (((L : ℝ) + 1) / 4 - 1) ≤
      ∑ n ∈ Finset.range ((R₀ * 2 ^ (m + 1)) ^ K), ‖b n‖ := by
  classical
  set I : Finset ℕ := Finset.Ico (2 ^ m) (2 ^ (m + 1))
  set B : ℕ := R₀ * 2 ^ (m + 1)
  have hR₀_pos : 0 < R₀ := by omega
  have hB_pos : 0 < B := Nat.mul_pos hR₀_pos (by positivity)
  have h2m1_le_B : 2 ^ (m + 1) ≤ B := Nat.le_mul_of_pos_left _ hR₀_pos
  have hcol_summ : ∀ n : ℕ, Summable (fun r : ℕ => ‖(t : ℂ) ^ r * cauchyPow v r n‖) := fun n =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have h1 : ‖cauchyPow v r n‖ ≤ 1 :=
        ((hcp_norm r).1.le_tsum n fun _ _ => norm_nonneg _).trans (hcp_norm r).2
      exact mul_le_of_le_one_right (by positivity) h1)
      (summable_geometric_of_lt_one ht_pos.le ht_lt1)
  let Pairs : Finset (Σ S : Finset ℕ, (S → I)) :=
    ((Finset.range K).powerset.filter fun S => S.card ≤ L).sigma fun S => Finset.univ
  let enc : (Σ S : Finset ℕ, (S → I)) → ℕ := fun p =>
    ∑ j : p.1, (p.2 j : ℕ) * B ^ (j : ℕ)
  obtain ⟨henc_lt_raw, henc_inj_raw⟩ := nikolski_enc_lt_and_inj (K := K) (m := m) hB_pos h2m1_le_B
  have henc_lt : ∀ p ∈ Pairs, enc p ∈ Finset.range (B ^ K) := fun p hp =>
    henc_lt_raw p (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).1)
  have henc_inj : ∀ p₁ ∈ Pairs, ∀ p₂ ∈ Pairs, enc p₁ = enc p₂ → p₁ = p₂ := fun p₁ hp₁ p₂ hp₂ h =>
    henc_inj_raw p₁ p₂
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).1).1)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).1).1) h
  let mainTerm : (Σ S : Finset ℕ, (S → I)) → ℂ := fun p =>
    ∑ r ∈ Finset.range R₀, (t : ℂ) ^ r * cauchyPow v r (enc p)
  let tailTerm : (Σ S : Finset ℕ, (S → I)) → ℂ := fun p =>
    ∑' k : ℕ, (t : ℂ) ^ (k + R₀) * cauchyPow v (k + R₀) (enc p)
  have hb_split : ∀ p : Σ S : Finset ℕ, (S → I),
      ‖b (enc p)‖ ≥ (1 + t) * (‖mainTerm p‖ - ‖tailTerm p‖) := by
    intro p
    have hsum := (hcol_summ (enc p)).of_norm.sum_add_tsum_nat_add R₀
    have hbeq : b (enc p) = ((1 + t : ℝ) : ℂ) * (mainTerm p + tailTerm p) := by
      rw [hb_eq, ← hsum]
    rw [hbeq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + t)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have htri := norm_add_le (mainTerm p + tailTerm p) (-tailTerm p)
    rw [add_neg_cancel_right, norm_neg] at htri
    linarith
  have hmain_norm : ∀ p ∈ Pairs,
      ‖mainTerm p‖ = t ^ p.1.card * ((K : ℝ)⁻¹ ^ p.1.card * (p.1.card ! : ℝ) *
        ((2 : ℝ) ^ m)⁻¹ ^ p.1.card) := by
    rintro ⟨S, d⟩ hp
    have hSf := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1
    have hS : S ⊆ Finset.range K := Finset.mem_powerset.mp hSf.1
    have hSL : S.card ≤ L := hSf.2
    let d' : ℕ → ℕ := fun j => if hj : j ∈ S then (d ⟨j, hj⟩ : ℕ) else 0
    have henc_eq : enc ⟨S, d⟩ = ∑ j ∈ S, d' j * B ^ j := by
      simp only [enc, d']
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.2]
    have hd'_mem : ∀ j ∈ S, d' j ∈ I := fun j hj => by
      simp only [d', dite_eq_left hj]
      exact (d ⟨j, hj⟩).2
    have hterm : ∀ r ∈ Finset.range R₀,
        (t : ℂ) ^ r * cauchyPow v r (enc ⟨S, d⟩) =
          if r = S.card then
            (t : ℂ) ^ S.card * (((K : ℝ) : ℂ)⁻¹ ^ S.card * (S.card ! : ℂ) * ∏ j ∈ S, u (d' j))
          else 0 := by
      intro r hr
      rw [henc_eq, cauchyPow_baseB_encode (Finset.mem_range.mp hr) u v hv_eq hS d' hd'_mem]
      by_cases hrc : r = S.card
      · subst hrc; simp
      · simp [hrc]
    have hcard_mem : S.card ∈ Finset.range R₀ := Finset.mem_range.2 (lt_of_le_of_lt hSL hLR₀)
    have hmain_eq : mainTerm ⟨S, d⟩ =
        (t : ℂ) ^ S.card * (((K : ℝ) : ℂ)⁻¹ ^ S.card * (S.card ! : ℂ) * ∏ j ∈ S, u (d' j)) := by
      simp only [mainTerm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range R₀) S.card,
        ite_eq_left hcard_mem]
    rw [hmain_eq, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
      Real.norm_of_nonneg (Nat.cast_nonneg K), Complex.norm_natCast, norm_prod]
    have hprod_u : ∏ j ∈ S, ‖u (d' j)‖ = ((2 : ℝ) ^ m)⁻¹ ^ S.card := by
      rw [Finset.prod_congr rfl fun j hj => hu_norm (d' j) (hd'_mem j hj), Finset.prod_const]
    rw [hprod_u]
  have hmain_sum : ((L : ℝ) + 1) / 4 ≤ ∑ p ∈ Pairs, ‖mainTerm p‖ := by
    rw [Finset.sum_congr rfl hmain_norm]
    exact nikolski_main_sum_ge hK_pos hLK hK_bound ht_pos ht_pow_ge
  have htail_sum : ∑ p ∈ Pairs, ‖tailTerm p‖ ≤ 1 := by
    have htail_le : ∀ p : Σ S : Finset ℕ, (S → I),
        ‖tailTerm p‖ ≤ ∑' k : ℕ, t ^ (k + R₀) * ‖cauchyPow v (k + R₀) (enc p)‖ := by
      intro p
      have hsumm : Summable (fun k : ℕ => ‖(t : ℂ) ^ (k + R₀) * cauchyPow v (k + R₀) (enc p)‖) :=
        (hcol_summ (enc p)).comp_injective (add_left_injective R₀)
      calc ‖tailTerm p‖
          ≤ ∑' k : ℕ, ‖(t : ℂ) ^ (k + R₀) * cauchyPow v (k + R₀) (enc p)‖ :=
            norm_tsum_le_tsum_norm hsumm
        _ = ∑' k : ℕ, t ^ (k + R₀) * ‖cauchyPow v (k + R₀) (enc p)‖ :=
            tsum_congr fun k => by
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hsumm_p : ∀ p : Σ S : Finset ℕ, (S → I),
        Summable (fun k : ℕ => t ^ (k + R₀) * ‖cauchyPow v (k + R₀) (enc p)‖) := fun p => by
      have h := (hcol_summ (enc p)).comp_injective (add_left_injective R₀)
      exact h.congr fun k => by
        dsimp only [Function.comp_apply]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hgeom_R₀ : Summable (fun k : ℕ => t ^ (k + R₀)) :=
      (summable_geometric_of_lt_one ht_pos.le ht_lt1).comp_injective (add_left_injective R₀)
    have hstep_le : ∀ k : ℕ,
        ∑ p ∈ Pairs, t ^ (k + R₀) * ‖cauchyPow v (k + R₀) (enc p)‖ ≤ t ^ (k + R₀) := fun k => by
      rw [← Finset.mul_sum]
      refine mul_le_of_le_one_right (pow_nonneg ht_pos.le _) ?_
      rw [← Finset.sum_image (f := fun n => ‖cauchyPow v (k + R₀) n‖) henc_inj]
      exact ((hcp_norm (k + R₀)).1.sum_le_tsum _ fun _ _ => norm_nonneg _).trans
        (hcp_norm (k + R₀)).2
    calc ∑ p ∈ Pairs, ‖tailTerm p‖
        ≤ ∑ p ∈ Pairs, ∑' k : ℕ, t ^ (k + R₀) * ‖cauchyPow v (k + R₀) (enc p)‖ :=
          Finset.sum_le_sum fun p _ => htail_le p
      _ = ∑' k : ℕ, ∑ p ∈ Pairs, t ^ (k + R₀) * ‖cauchyPow v (k + R₀) (enc p)‖ :=
          (Summable.tsum_finsetSum fun p _ => hsumm_p p).symm
      _ ≤ ∑' k : ℕ, t ^ (k + R₀) :=
          (Summable.of_nonneg_of_le
            (fun _ => Finset.sum_nonneg fun _ _ => by positivity)
            hstep_le hgeom_R₀).tsum_le_tsum hstep_le hgeom_R₀
      _ = t ^ R₀ / (1 - t) := by
          have : (fun k : ℕ => t ^ (k + R₀)) = fun k => t ^ R₀ * t ^ k := by
            funext k; rw [pow_add, mul_comm]
          rw [this, tsum_mul_left, tsum_geometric_of_lt_one ht_pos.le ht_lt1, div_eq_mul_inv]
      _ ≤ 1 := ht_tail_le1
  have hsub_enc : Pairs.image enc ⊆ Finset.range (B ^ K) := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    exact henc_lt p hp
  calc (1 + t) * (((L : ℝ) + 1) / 4 - 1)
      ≤ (1 + t) * ((∑ p ∈ Pairs, ‖mainTerm p‖) - ∑ p ∈ Pairs, ‖tailTerm p‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = ∑ p ∈ Pairs, (1 + t) * (‖mainTerm p‖ - ‖tailTerm p‖) := by
        rw [← Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ ≤ ∑ p ∈ Pairs, ‖b (enc p)‖ := Finset.sum_le_sum fun p _ => hb_split p
    _ = ∑ n ∈ Pairs.image enc, ‖b n‖ := (Finset.sum_image (f := fun n => ‖b n‖) henc_inj).symm
    _ ≤ ∑ n ∈ Finset.range (B ^ K), ‖b n‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_enc fun _ _ _ => norm_nonneg _

/-- **Nikolski's lower bound (`0 < δ < 1 / 2`)**: no uniform bound exists on `‖f⁻¹‖_{W₊}` for
`f ∈ W₊` with `‖f‖_{W₊} ≤ 1` and `|f| ≥ δ` on `𝔻`. -/
theorem not_inverseBounded_of_lt_half {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    ¬ InverseBounded δ := by
  classical
  rintro ⟨M, hM⟩
  -- Step 1: Choose parameters `L`, `K`, `t`, `m`, `R₀`, `B`.
  obtain ⟨L, hL⟩ := exists_nat_gt (4 * (max M 0 + 2))
  let K : ℕ := 2 * L ^ 2 + 1
  have hK_pos : 0 < K := by positivity
  have hLK : L ≤ K := by
    change L ≤ 2 * L ^ 2 + 1
    nlinarith
  have hK_bound : (L : ℝ) ^ 2 / (K : ℝ) ≤ 1 / 2 := by
    simp only [K]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let t : ℝ := 1 - 1 / (2 * ((L : ℝ) + 1))
  have ht_ge_half : (1 / 2 : ℝ) ≤ t := by
    have h1 : (2 : ℝ) ≤ 2 * ((L : ℝ) + 1) := by linarith
    have h2 : 1 / (2 * ((L : ℝ) + 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) h1
    linarith
  have ht_pos : 0 < t := by linarith
  have ht_lt1 : t < 1 := by
    have : 0 < 1 / (2 * ((L : ℝ) + 1)) := by positivity
    linarith
  have ht_pow_ge : ∀ r ≤ L, (1 / 2 : ℝ) ≤ t ^ r := by
    intro r hr
    have hbase : (1 / 2 : ℝ) ≤ t ^ L := by
      have hbern := prod_one_sub_ge_one_sub_sum (fun _ => 1 / (2 * ((L : ℝ) + 1)))
        (fun _ => by positivity)
        (fun _ => (one_div_le_one_div_of_le (by norm_num)
          (by linarith : (2 : ℝ) ≤ 2 * ((L : ℝ) + 1))).trans (by norm_num)) L
      simp only [Finset.prod_const, Finset.card_range, Finset.sum_const, nsmul_eq_mul] at hbern
      have hle : (L : ℝ) * (1 / (2 * ((L : ℝ) + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    exact hbase.trans (pow_le_pow_of_le_one ht_pos.le ht_lt1.le hr)
  -- Choose `m` so `√(2 / 2^m) ≤ 1 - 2 * δ`.
  have h12δ_pos : 0 < 1 - 2 * δ := by linarith
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (2 / (1 - 2 * δ) ^ 2)
  have hm_pow : 2 / (2 : ℝ) ^ m ≤ (1 - 2 * δ) ^ 2 := by
    have h2m : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
    have hgt : 2 / (1 - 2 * δ) ^ 2 < (2 : ℝ) ^ m := hm_gt.trans h2m
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity : 0 < (1 - 2 * δ) ^ 2)).1 hgt
    linarith
  -- Choose `R₀ > L` so `t ^ R₀ / (1 - t) ≤ 1`.
  have ht_lim : Tendsto (fun R : ℕ => t ^ R / (1 - t)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht_pos.le ht_lt1).div_const (1 - t)
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.1 ht_lim 1 zero_lt_one
  let R₀ : ℕ := max (L + 1) R₁
  have hLR₀ : L < R₀ := lt_of_lt_of_le (Nat.lt_succ_self L) (le_max_left _ _)
  have hR₀_pos : 0 < R₀ := by omega
  have ht_tail_le1 : t ^ R₀ / (1 - t) ≤ 1 := by
    have h1 := (hR₁ R₀ (le_max_right _ _)).le
    have hnn : 0 ≤ t ^ R₀ / (1 - t) := div_nonneg (pow_nonneg ht_pos.le _) (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
    exact h1
  let B : ℕ := R₀ * 2 ^ (m + 1)
  have hB_pos : 0 < B := Nat.mul_pos hR₀_pos (by positivity)
  have h2m1_le_B : 2 ^ (m + 1) ≤ B := Nat.le_mul_of_pos_left _ hR₀_pos
  -- Step 2: Construct `u`, `v`, `a`, and `b`.
  let I : Finset ℕ := Finset.Ico (2 ^ m) (2 ^ (m + 1))
  have hI_card : I.card = 2 ^ m := by
    simp only [I, Nat.card_Ico, pow_succ]
    omega
  let u : ℕ → ℂ := fun d =>
    if d ∈ I then ((2 : ℂ) ^ m)⁻¹ * (rsP m (d - 2 ^ m) : ℂ) else 0
  have hu_norm : ∀ d ∈ I, ‖u d‖ = ((2 : ℝ) ^ m)⁻¹ := by
    intro d hd
    have hsub : d - 2 ^ m < 2 ^ m := by
      have ⟨h1, h2⟩ := Finset.mem_Ico.mp hd
      rw [pow_succ] at h2
      omega
    obtain ⟨hp1, _⟩ := rsPQ_abs_eq_one m (d - 2 ^ m) hsub
    simp only [u, hd, ↓reduceIte, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, hp1, mul_one]
  have hu_sum_norm : ∑ d ∈ I, ‖u d‖ = 1 := by
    rw [Finset.sum_congr rfl hu_norm, Finset.sum_const, hI_card, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity : ((2 : ℝ) ^ m) ≠ 0)
  have hu_eval_le : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑ d ∈ I, u d * z ^ d‖ ≤ 1 - 2 * δ := by
    intro z hz
    have hshift : ∑ d ∈ I, u d * z ^ d =
        ((2 : ℂ) ^ m)⁻¹ * z ^ (2 ^ m) *
          ∑ n ∈ Finset.range (2 ^ m), (rsP m n : ℂ) * z ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun d => d - 2 ^ m) ?_ ?_ ?_ ?_
      · intro d hd
        have ⟨h1, h2⟩ := Finset.mem_Ico.mp hd
        rw [Finset.mem_range]
        rw [pow_succ] at h2
        omega
      · intro d₁ h₁ d₂ h₂ hEq
        dsimp only at hEq
        have ⟨h1a, _⟩ := Finset.mem_Ico.mp h₁
        have ⟨h2a, _⟩ := Finset.mem_Ico.mp h₂
        omega
      · intro n hn
        have hn' : n < 2 ^ m := Finset.mem_range.mp hn
        refine ⟨n + 2 ^ m, Finset.mem_Ico.2 ⟨Nat.le_add_left _ _, ?_⟩, Nat.add_sub_cancel _ _⟩
        rw [pow_succ]
        omega
      · intro d hd
        have ⟨h1, _⟩ := Finset.mem_Ico.mp hd
        simp only [u, hd, ↓reduceIte]
        have hpow : z ^ d = z ^ (2 ^ m) * z ^ (d - 2 ^ m) := by
          rw [← pow_add, Nat.add_sub_of_le h1]
        rw [hpow]
        ring
    rw [hshift, norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, Complex.norm_ofNat]
    have hP_sq : ‖∑ n ∈ Finset.range (2 ^ m), (rsP m n : ℂ) * z ^ n‖ ^ 2 ≤ (2 : ℝ) ^ (m + 1) := by
      have := rsPQ_eval_norm_sq_le z hz m
      have : 0 ≤ ‖∑ n ∈ Finset.range (2 ^ m), (rsQ m n : ℂ) * z ^ n‖ ^ 2 := sq_nonneg _
      linarith
    have hsq_le : (((2 : ℝ) ^ m)⁻¹ * ‖z‖ ^ 2 ^ m *
        ‖∑ n ∈ Finset.range (2 ^ m), (rsP m n : ℂ) * z ^ n‖) ^ 2 ≤ (1 - 2 * δ) ^ 2 := by
      have hz_pow : ‖z‖ ^ (2 ^ m) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
      have h1 : ((2 : ℝ) ^ m)⁻¹ * ‖z‖ ^ 2 ^ m *
          ‖∑ n ∈ Finset.range (2 ^ m), (rsP m n : ℂ) * z ^ n‖ ≤
          ((2 : ℝ) ^ m)⁻¹ * ‖∑ n ∈ Finset.range (2 ^ m), (rsP m n : ℂ) * z ^ n‖ := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_of_le_one_left (norm_nonneg _) hz_pow
      calc (((2 : ℝ) ^ m)⁻¹ * ‖z‖ ^ 2 ^ m *
              ‖∑ n ∈ Finset.range (2 ^ m), (rsP m n : ℂ) * z ^ n‖) ^ 2
          ≤ (((2 : ℝ) ^ m)⁻¹ *
              ‖∑ n ∈ Finset.range (2 ^ m), (rsP m n : ℂ) * z ^ n‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = (((2 : ℝ) ^ m)⁻¹) ^ 2 *
              ‖∑ n ∈ Finset.range (2 ^ m), (rsP m n : ℂ) * z ^ n‖ ^ 2 := mul_pow _ _ 2
        _ ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2 * (2 : ℝ) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left hP_sq (by positivity)
        _ = 2 / (2 : ℝ) ^ m := by rw [pow_succ (2 : ℝ) m]; field_simp
        _ ≤ (1 - 2 * δ) ^ 2 := hm_pow
    nlinarith [sq_nonneg (((2 : ℝ) ^ m)⁻¹ * ‖z‖ ^ 2 ^ m *
      ‖∑ n ∈ Finset.range (2 ^ m), (rsP m n : ℂ) * z ^ n‖ - (1 - 2 * δ))]
  let v : ℕ → ℂ := fun n =>
    ((K : ℝ) : ℂ)⁻¹ * ∑ j ∈ Finset.range K, ∑ d ∈ I, if n = d * B ^ j then u d else 0
  have hv_zero_ge : ∀ n ≥ B ^ K, v n = 0 := by
    intro n hn
    simp only [v]
    suffices h : ∑ j ∈ Finset.range K, ∑ d ∈ I, (if n = d * B ^ j then u d else 0) = 0 by
      rw [h, mul_zero]
    refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun d hd => ?_
    have hjlt : j < K := Finset.mem_range.mp hj
    have hdlt : d < B := lt_of_lt_of_le (Finset.mem_Ico.mp hd).2 h2m1_le_B
    have hlt : d * B ^ j < B ^ K := by
      calc d * B ^ j < B * B ^ j := Nat.mul_lt_mul_of_pos_right hdlt (by positivity)
        _ = B ^ (j + 1) := by rw [pow_succ]; ring
        _ ≤ B ^ K := Nat.pow_le_pow_right hB_pos hjlt
    exact ite_eq_right (by omega)
  have hv_zero : v 0 = 0 := by
    simp only [v]
    suffices h : ∑ j ∈ Finset.range K, ∑ d ∈ I, (if (0 : ℕ) = d * B ^ j then u d else 0) = 0 by
      rw [h, mul_zero]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun d hd => ?_
    have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) (Finset.mem_Ico.mp hd).1
    have hprod_pos : 0 < d * B ^ j := Nat.mul_pos hd_pos (by positivity)
    exact ite_eq_right (by omega)
  have hv_summ : Summable (fun n => ‖v n‖) :=
    summable_of_ne_finset_zero (s := Finset.range (B ^ K)) fun n hn => by
      rw [hv_zero_ge n (Nat.not_lt.mp (by simpa [Finset.mem_range] using hn)), norm_zero]
  have hv_norm_le1 : ∑' n, ‖v n‖ ≤ 1 := by
    rw [tsum_eq_sum (s := Finset.range (B ^ K)) fun n hn => by
      rw [hv_zero_ge n (Nat.not_lt.mp (by simpa [Finset.mem_range] using hn)), norm_zero]]
    calc ∑ n ∈ Finset.range (B ^ K), ‖v n‖
        ≤ ∑ n ∈ Finset.range (B ^ K), ((K : ℝ))⁻¹ *
            ∑ j ∈ Finset.range K, ∑ d ∈ I, ‖if n = d * B ^ j then u d else 0‖ := by
          refine Finset.sum_le_sum fun n _ => ?_
          simp only [v, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Nat.cast_nonneg K)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
      _ = (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, ∑ d ∈ I,
            ∑ n ∈ Finset.range (B ^ K), (if n = d * B ^ j then ‖u d‖ else 0) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun n _ => ?_
          split_ifs <;> simp
      _ = (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, ∑ d ∈ I, ‖u d‖ := by
          congr 1
          refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun d hd => ?_
          have hjlt : j < K := Finset.mem_range.mp hj
          have hdlt : d < B := lt_of_lt_of_le (Finset.mem_Ico.mp hd).2 h2m1_le_B
          have hmem : d * B ^ j ∈ Finset.range (B ^ K) := by
            rw [Finset.mem_range]
            calc d * B ^ j < B * B ^ j := Nat.mul_lt_mul_of_pos_right hdlt (by positivity)
              _ = B ^ (j + 1) := by rw [pow_succ]; ring
              _ ≤ B ^ K := Nat.pow_le_pow_right hB_pos hjlt
          rw [Finset.sum_ite_eq' (Finset.range (B ^ K)) (d * B ^ j), ite_eq_left hmem]
      _ = 1 := by
          simp only [hu_sum_norm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ (by positivity)
  have hv_eval : ∀ z : ℂ, ∑' n, v n * z ^ n =
      ((K : ℝ) : ℂ)⁻¹ * ∑ j ∈ Finset.range K, ∑ d ∈ I, u d * (z ^ (B ^ j)) ^ d := by
    intro z
    rw [tsum_eq_sum (s := Finset.range (B ^ K)) fun n hn => by
      rw [hv_zero_ge n (Nat.not_lt.mp (by simpa [Finset.mem_range] using hn)), zero_mul]]
    simp only [v, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hjlt : j < K := Finset.mem_range.mp hj
    have hdlt : d < B := lt_of_lt_of_le (Finset.mem_Ico.mp hd).2 h2m1_le_B
    have hmem : d * B ^ j ∈ Finset.range (B ^ K) := by
      rw [Finset.mem_range]
      calc d * B ^ j < B * B ^ j := Nat.mul_lt_mul_of_pos_right hdlt (by positivity)
        _ = B ^ (j + 1) := by rw [pow_succ]; ring
        _ ≤ B ^ K := Nat.pow_le_pow_right hB_pos hjlt
    have hite : ∀ n : ℕ, (if n = d * B ^ j then u d else 0) * z ^ n =
        if n = d * B ^ j then u d * z ^ n else 0 := fun n => by split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_ite_eq' (Finset.range (B ^ K)) (d * B ^ j), ite_eq_left hmem,
      ← pow_mul, mul_comm (B ^ j) d]
  have hv_eval_le : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑' n, v n * z ^ n‖ ≤ 1 - 2 * δ := by
    intro z hz
    rw [hv_eval z, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg K)]
    calc (K : ℝ)⁻¹ * ‖∑ j ∈ Finset.range K, ∑ d ∈ I, u d * (z ^ (B ^ j)) ^ d‖
        ≤ (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, ‖∑ d ∈ I, u d * (z ^ (B ^ j)) ^ d‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (K : ℝ)⁻¹ * ∑ _j ∈ Finset.range K, (1 - 2 * δ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
          exact hu_eval_le (z ^ (B ^ j)) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz)
      _ = 1 - 2 * δ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [(show (K : ℝ) ≠ 0 by positivity)]
  -- Define `a(n)` representing `f(z) = (1 + t)⁻¹ (1 - t v(z))`.
  let a : ℕ → ℂ := fun n =>
    (((1 + t : ℝ) : ℂ)⁻¹) * ((if n = 0 then (1 : ℂ) else 0) - (t : ℂ) * v n)
  have ha_zero_ge : ∀ n ≥ B ^ K, a n = 0 := fun n hn => by
    have hpos : 0 < B ^ K := by positivity
    have hne : n ≠ 0 := by omega
    simp [a, hne, hv_zero_ge n hn]
  have ha_summ : Summable (fun n => ‖a n‖) :=
    summable_of_ne_finset_zero (s := Finset.range (B ^ K)) fun n hn => by
      rw [ha_zero_ge n (Nat.not_lt.mp (by simpa [Finset.mem_range] using hn)), norm_zero]
  have ha_norm_le1 : ∑' n, ‖a n‖ ≤ 1 := by
    have hle : ∀ n : ℕ, ‖a n‖ ≤ (1 + t)⁻¹ * ((if n = 0 then (1 : ℝ) else 0) + t * ‖v n‖) := by
      intro n
      simp only [a, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by linarith : 0 ≤ 1 + t)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖(if n = 0 then (1 : ℂ) else 0) - (t : ℂ) * v n‖
          ≤ ‖if n = 0 then (1 : ℂ) else 0‖ + ‖(t : ℂ) * v n‖ := norm_sub_le _ _
        _ = (if n = 0 then (1 : ℝ) else 0) + t * ‖v n‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
            congr 1
            by_cases hn : n = 0 <;> simp [hn]
    have hsum_rhs : Summable (fun n : ℕ =>
        (1 + t)⁻¹ * ((if n = 0 then (1 : ℝ) else 0) + t * ‖v n‖)) :=
      ((summable_of_ne_finset_zero (s := {0}) fun n hn => by
        simp [Finset.mem_singleton.not.mp hn]).add (hv_summ.mul_left t)).mul_left _
    calc ∑' n, ‖a n‖
        ≤ ∑' n, (1 + t)⁻¹ * ((if n = 0 then (1 : ℝ) else 0) + t * ‖v n‖) :=
          ha_summ.tsum_le_tsum hle hsum_rhs
      _ = (1 + t)⁻¹ * (1 + t * ∑' n, ‖v n‖) := by
          rw [tsum_mul_left, Summable.tsum_add
            (summable_of_ne_finset_zero (s := {0}) fun n hn => by
              simp [Finset.mem_singleton.not.mp hn]) (hv_summ.mul_left t),
            tsum_ite_eq, tsum_mul_left]
      _ ≤ (1 + t)⁻¹ * (1 + t * 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [hv_norm_le1]
      _ = 1 := by field_simp [(show 1 + t ≠ 0 by linarith)]
  have ha_eval : ∀ z : ℂ, ∑' n, a n * z ^ n =
      (((1 + t : ℝ) : ℂ)⁻¹) * (1 - (t : ℂ) * ∑' n, v n * z ^ n) := by
    intro z
    have hvz_summ : Summable (fun n => v n * z ^ n) :=
      summable_of_ne_finset_zero (s := Finset.range (B ^ K)) fun n hn => by
        rw [hv_zero_ge n (Nat.not_lt.mp (by simpa [Finset.mem_range] using hn)), zero_mul]
    have h1_summ : Summable (fun n : ℕ => (if n = 0 then (1 : ℂ) else 0) * z ^ n) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn => by
        simp [Finset.mem_singleton.not.mp hn]
    have hterm : (fun n : ℕ => a n * z ^ n) = fun n =>
        (((1 + t : ℝ) : ℂ)⁻¹) *
          ((if n = 0 then (1 : ℂ) else 0) * z ^ n - (t : ℂ) * (v n * z ^ n)) := by
      funext n; simp only [a]; ring
    rw [hterm, tsum_mul_left, Summable.tsum_sub h1_summ (hvz_summ.mul_left _), tsum_mul_left]
    have h1 : ∑' n : ℕ, (if n = 0 then (1 : ℂ) else 0) * z ^ n = 1 := by
      rw [tsum_eq_single 0 fun n hn => by simp [hn]]
      simp
    rw [h1]
  have ha_low : ∀ z ∈ Metric.ball (0 : ℂ) 1, δ ≤ ‖∑' n, a n * z ^ n‖ := by
    intro z hz
    have hz_le1 : ‖z‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < 1).le
    rw [ha_eval z, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 + t)]
    have htv_le : ‖(t : ℂ) * ∑' n, v n * z ^ n‖ ≤ 1 - 2 * δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖∑' n, v n * z ^ n‖ ≤ 1 * (1 - 2 * δ) :=
            mul_le_mul ht_lt1.le (hv_eval_le z hz_le1) (norm_nonneg _) zero_le_one
        _ = 1 - 2 * δ := one_mul _
    have hsub_ge : 2 * δ ≤ ‖1 - (t : ℂ) * ∑' n, v n * z ^ n‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * ∑' n, v n * z ^ n)
      rw [norm_one] at htri
      linarith
    calc δ = (2 : ℝ)⁻¹ * (2 * δ) := by ring
      _ ≤ (1 + t)⁻¹ * ‖1 - (t : ℂ) * ∑' n, v n * z ^ n‖ :=
          mul_le_mul (inv_anti₀ (by linarith) (by linarith : 1 + t ≤ 2))
            hsub_ge (by positivity) (by positivity)
  -- Define `b(n)` as the Taylor coefficients of `f(z)⁻¹ = (1 + t) ∑_{r ≥ 0} t^r v(z)^r`.
  let b : ℕ → ℂ := fun n => ((1 + t : ℝ) : ℂ) * ∑' r : ℕ, (t : ℂ) ^ r * cauchyPow v r n
  have hcp_norm : ∀ r : ℕ, Summable (fun n => ‖cauchyPow v r n‖) ∧
      ∑' n, ‖cauchyPow v r n‖ ≤ 1 := fun r => by
    obtain ⟨hs, hle⟩ := summable_norm_cauchyPow_and_tsum_le hv_summ r
    exact ⟨hs, hle.trans (pow_le_one₀ (tsum_nonneg fun _ => norm_nonneg _) hv_norm_le1)⟩
  have hb_hasSum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n => b n * z ^ n) (∑' n, a n * z ^ n)⁻¹ := by
    intro z hz
    have hz_le1 : ‖z‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < 1).le
    let F : ℕ × ℕ → ℂ := fun p =>
      ((1 + t : ℝ) : ℂ) * ((t : ℂ) ^ p.1 * (cauchyPow v p.1 p.2 * z ^ p.2))
    have hF_row : ∀ r : ℕ, Summable (fun n => ‖F (r, n)‖) ∧
        ∑' n, ‖F (r, n)‖ ≤ (1 + t) * t ^ r := by
      intro r
      obtain ⟨hrs, hrt⟩ := hcp_norm r
      have hle : ∀ n, ‖F (r, n)‖ ≤ (1 + t) * t ^ r * ‖cauchyPow v r n‖ := fun n => by
        simp only [F, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (by linarith : 0 ≤ 1 + t), Real.norm_of_nonneg ht_pos.le]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz_le1))
          (by positivity)
      have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (hrs.mul_left _)
      refine ⟨hs, (hs.tsum_le_tsum hle (hrs.mul_left _)).trans ?_⟩
      rw [tsum_mul_left]
      exact mul_le_of_le_one_right (by positivity) hrt
    have hF_norm : Summable (fun p : ℕ × ℕ => ‖F p‖) :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
        ⟨fun r => (hF_row r).1,
          Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
            (fun r => (hF_row r).2)
            ((summable_geometric_of_lt_one ht_pos.le ht_lt1).mul_left _)⟩
    have hF : Summable F := hF_norm.of_norm
    let w : ℂ := (t : ℂ) * ∑' n, v n * z ^ n
    have hw_lt1 : ‖w‖ < 1 := by
      simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖∑' n, v n * z ^ n‖ ≤ t * (1 - 2 * δ) :=
            mul_le_mul_of_nonneg_left (hv_eval_le z hz_le1) ht_pos.le
        _ < 1 * 1 := mul_lt_mul'' ht_lt1 (by linarith) ht_pos.le (by linarith)
        _ = 1 := one_mul 1
    have hS_eq : ∑' p, F p = (∑' n, a n * z ^ n)⁻¹ := by
      have h1 : HasSum (fun r : ℕ => ((1 + t : ℝ) : ℂ) * w ^ r) (∑' p, F p) :=
        hF.hasSum.prod_fiberwise fun r => by
          have hrow := ((hasSum_cauchyPow_mul_pow hv_summ hz_le1 r).mul_left ((t : ℂ) ^ r)).mul_left
            ((1 + t : ℝ) : ℂ)
          simpa only [F, w, mul_pow] using hrow
      have h2 : HasSum (fun r : ℕ => ((1 + t : ℝ) : ℂ) * w ^ r)
          (((1 + t : ℝ) : ℂ) * (1 - w)⁻¹) :=
        (hasSum_geometric_of_norm_lt_one hw_lt1).mul_left _
      rw [h1.unique h2, ha_eval z, mul_inv, inv_inv, mul_comm]
    have hswap : HasSum (fun p : ℕ × ℕ => F p.swap) (∑' p, F p) :=
      (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hF.hasSum
    rw [hS_eq] at hswap
    refine hswap.prod_fiberwise fun n => ?_
    have hcol_norm : Summable (fun r : ℕ => ‖(t : ℂ) ^ r * cauchyPow v r n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
        (summable_geometric_of_lt_one ht_pos.le ht_lt1)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have h1 : ‖cauchyPow v r n‖ ≤ 1 :=
        ((hcp_norm r).1.le_tsum n fun _ _ => norm_nonneg _).trans (hcp_norm r).2
      exact mul_le_of_le_one_right (by positivity) h1
    have hcol := (hcol_norm.of_norm.hasSum.mul_left ((1 + t : ℝ) : ℂ)).mul_right (z ^ n)
    refine hcol.congr_fun fun r => ?_
    simp only [F, Prod.swap_prod_mk]
    ring
  -- Step 3: Extract the large lower bound on `∑ n ∈ range (B ^ K), ‖b n‖`.
  have hbig_sum := nikolski_lower_bound_partial_sum hK_pos hLK hK_bound hLR₀ ht_pos ht_lt1
    ht_pow_ge ht_tail_le1 u v b hu_norm (fun _ => rfl) (fun _ => rfl) hcp_norm
  have hbig : M < ∑ n ∈ Finset.range (B ^ K), ‖b n‖ := by
    calc M ≤ max M 0 := le_max_left _ _
      _ < ((L : ℝ) + 1) / 4 - 1 := by linarith
      _ ≤ (1 + t) * (((L : ℝ) + 1) / 4 - 1) := by
          have : 0 ≤ ((L : ℝ) + 1) / 4 - 1 := by linarith [le_max_right M 0]
          nlinarith
      _ ≤ ∑ n ∈ Finset.range (B ^ K), ‖b n‖ := hbig_sum
  have hsmall := hM a b ha_summ ha_norm_le1 ha_low hb_hasSum (B ^ K)
  linarith

/-! ### 5. Main theorem: `δ₁(W₊, 𝔻) = 1 / 2` -/

/-- **Nikolski's theorem (Hayman–Lingham Problem 5.42, H. S. Shapiro)**: the infimum of all
`δ > 0` for which `‖f⁻¹‖_{W₊}` admits a uniform bound over `{f ∈ W₊ : ‖f‖_{W₊} ≤ 1, |f| ≥ δ}`
is `1 / 2`. -/
theorem criticalDeltaIsOneHalf_holds : criticalDeltaIsOneHalf := by
  unfold criticalDeltaIsOneHalf
  set S : Set ℝ := {δ : ℝ | 0 < δ ∧ InverseBounded δ}
  have hS_ne : S.Nonempty := ⟨1, zero_lt_one, 1 / (2 * 1 - 1),
    inverseBoundedBy_of_half_lt (by norm_num)⟩
  have hS_lb : ∀ δ ∈ S, (1 / 2 : ℝ) ≤ δ := by
    intro δ ⟨hδ0, hδb⟩
    by_contra hlt
    exact not_inverseBounded_of_lt_half hδ0 (lt_of_not_ge hlt) hδb
  have hS_bdd : BddBelow S := ⟨1 / 2, hS_lb⟩
  refine le_antisymm ?_ (le_csInf hS_ne hS_lb)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hmem : (1 / 2 : ℝ) + ε ∈ S :=
    ⟨by linarith, 1 / (2 * (1 / 2 + ε) - 1), inverseBoundedBy_of_half_lt (by linarith)⟩
  exact csInf_le hS_bdd hmem

end

end MathlibExt.Analysis.Complex.WienerAlgebraInverseThreshold
