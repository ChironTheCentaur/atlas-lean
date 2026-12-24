/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RandomFunctional
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Moments of a Random Vector in a Hilbert Space

* `stronglyMeasurable_of_inner`: a map into a separable Hilbert space is measurable if all its
  coordinates are.
* `exists_moment_le`: let `a` be the random vector of `exists_randomVector`, so that
  `⟪a, h⟫ = S (x ↦ ⟪κ x, h⟫)`. If `𝔼 (S F)^(2m) ≤ c (C ‖F‖²)^m` for all `F`, then
  `𝔼 ‖a‖^(2m) ≤ c (C q)^m`, where `q` depends on the kernel `κ` only. This is the triangle
  inequality in `L^m` for `‖a‖² = ∑ ⟪a, b_j⟫²`.
-/

@[expose] public section

namespace StatMech.RandomFunctional

open MeasureTheory Filter Topology Finset
open scoped InnerProductSpace ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Weak measurability gives strong measurability in a separable Hilbert space. -/
lemma stronglyMeasurable_of_inner {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ H) {a : Ω → H}
    (ha : ∀ h, Measurable fun ω => ⟪a ω, h⟫_ℝ) : StronglyMeasurable a := by
  refine stronglyMeasurable_of_tendsto (atTop : Filter (Finset ι))
    (f := fun s ω => ∑ j ∈ s, ⟪b j, a ω⟫_ℝ • b j) (fun s => ?_)
    (tendsto_pi_nhds.mpr fun ω => ?_)
  · refine Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_
    have : Measurable fun ω => ⟪b j, a ω⟫_ℝ := by
      simpa only [real_inner_comm] using ha (b j)
    exact this.stronglyMeasurable.smul_const _
  · have := b.hasSum_repr (a ω)
    simp only [b.repr_apply_apply] at this
    exact this

/-- The `m`-th power of a finite sum of squares, on average. -/
lemma integral_sum_sq_pow_le [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) {Y : ι → Ω → ℝ}
    {q : ι → ℝ} (hq : ∀ j, 0 < q j) {c : ℝ} (hc : 1 ≤ c) {m : ℕ}
    (hi : ∀ j, Integrable (fun ω => Y j ω ^ (2 * m)) μ)
    (hb : ∀ j, ∫ ω, Y j ω ^ (2 * m) ∂μ ≤ c * q j ^ m) :
    ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ s, Y j ω ^ 2) ^ m) ∂μ ≤
      ENNReal.ofReal (c * (∑ j ∈ s, q j) ^ m) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [sum_empty, lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (by positivity) hc)
  have hQ : 0 < ∑ j ∈ s, q j := sum_pos (fun j _ => hq j) hs
  set Q := ∑ j ∈ s, q j
  have h1 : ∀ ω, (∑ j ∈ s, Y j ω ^ 2) ^ m ≤
      ∑ j ∈ s, Q ^ m * (q j / Q / q j ^ m) * Y j ω ^ (2 * m) := fun ω => by
    have h2 := Real.pow_arith_mean_le_arith_mean_pow s (fun j => q j / Q)
      (fun j => Y j ω ^ 2 / q j) (fun j _ => (div_pos (hq j) hQ).le)
      (by rw [← sum_div, div_self hQ.ne']) (fun j _ => div_nonneg (sq_nonneg _) (hq j).le) m
    have h3 : ∑ j ∈ s, Y j ω ^ 2 = Q * ∑ j ∈ s, q j / Q * (Y j ω ^ 2 / q j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have := (hq j).ne'
      field_simp
    rw [h3, mul_pow]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [div_pow, ← pow_mul]; ring
  have hint : Integrable (fun ω => ∑ j ∈ s, Q ^ m * (q j / Q / q j ^ m) * Y j ω ^ (2 * m)) μ :=
    integrable_finsetSum _ fun j _ => (hi j).const_mul _
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (h1 ω)).trans ?_
  have h0 : ∀ ω, 0 ≤ ∑ j ∈ s, Q ^ m * (q j / Q / q j ^ m) * Y j ω ^ (2 * m) := fun ω =>
    (pow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _).trans (h1 ω)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall h0),
    integral_finsetSum _ fun j _ => (hi j).const_mul _]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ ∑ j ∈ s, Q ^ m * (q j / Q / q j ^ m) * (c * q j ^ m) := by
        refine sum_le_sum fun j _ => ?_
        rw [integral_const_mul]
        have := hq j
        exact mul_le_mul_of_nonneg_left (hb j) (by positivity)
    _ = ∑ j ∈ s, c * Q ^ m * (q j / Q) := sum_congr rfl fun j _ => by
        have := (hq j).ne'
        field_simp
    _ = c * Q ^ m := by rw [← mul_sum, ← sum_div, div_self hQ.ne', mul_one]

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}

/-- **Moments of the random vector.** The constant `q` depends only on the kernel. -/
theorem exists_moment_le [CompleteSpace H] [SecondCountableTopology H] {κ : E → H}
    (hm : ∀ h, AEStronglyMeasurable (fun x => ⟪κ x, h⟫_ℝ) ν)
    (hκ : MemLp (fun x => ‖κ x‖) 2 ν) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ {μ : Measure Ω} [IsProbabilityMeasure μ] (S : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ)
      {a : Ω → H}, (∀ h, Measurable fun ω => ⟪a ω, h⟫_ℝ) →
      (∀ h, (fun ω => ⟪a ω, h⟫_ℝ) =ᵐ[μ] S (kernelOp κ hm hκ h)) →
      StronglyMeasurable a ∧ ∀ {C c : ℝ} {m : ℕ}, 0 < C → 1 ≤ c →
        (∀ F, Integrable (fun ω => S F ω ^ (2 * m)) μ ∧
          ∫ ω, S F ω ^ (2 * m) ∂μ ≤ c * (C * ‖F‖ ^ 2) ^ m) →
        Integrable (fun ω => ‖a ω‖ ^ (2 * m)) μ ∧
          ∫ ω, ‖a ω‖ ^ (2 * m) ∂μ ≤ c * (C * q) ^ m := by
  classical
  obtain ⟨w, b, hbw⟩ := exists_hilbertBasis ℝ H
  have hw : Countable w := countable_of_hilbertBasis b hbw
  have := Encodable.ofCountable w
  obtain ⟨ε, hε, e, he, -⟩ := posSumOfEncodable one_pos w
  have hs := (summable_sq_kernelOp hm hκ b.orthonormal).add he.summable
  let r : w → ℝ := fun j => ‖kernelOp κ hm hκ (b j)‖ ^ 2 + ε j
  have hr : ∀ j, 0 < r j := fun j => add_pos_of_nonneg_of_pos (sq_nonneg _) (hε j)
  have hq0 : 0 ≤ ∑' j, r j := tsum_nonneg fun j => (hr j).le
  refine ⟨∑' j, r j, hq0, fun {μ} _ S {a} ham ha => ?_⟩
  have hsm := stronglyMeasurable_of_inner b ham
  refine ⟨hsm, fun {C c m} hC hc hS => ?_⟩
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hY : ∀ j, (fun ω => ⟪a ω, b j⟫_ℝ ^ (2 * m)) =ᵐ[μ]
      fun ω => S (kernelOp κ hm hκ (b j)) ω ^ (2 * m) := fun j =>
    (ha (b j)).mono fun ω h => by beta_reduce at h ⊢; rw [h]
  have h1 : ∀ s : Finset w, ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ s, ⟪a ω, b j⟫_ℝ ^ 2) ^ m) ∂μ ≤
      ENNReal.ofReal (c * (C * ∑' j, r j) ^ m) := fun s => by
    refine (integral_sum_sq_pow_le s (q := fun j => C * r j) (fun j => mul_pos hC (hr j)) hc
      (fun j => (hS _).1.congr (hY j).symm) fun j => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · rw [integral_congr_ae (hY j)]
      refine (hS _).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left ?_ hC.le) m) hc0)
      exact le_add_of_nonneg_right (hε j).le
    · rw [← mul_sum]
      have h2 : 0 ≤ ∑ j ∈ s, r j := sum_nonneg fun j _ => (hr j).le
      have h3 : ∑ j ∈ s, r j ≤ ∑' j, r j := hs.sum_le_tsum s fun j _ => (hr j).le
      gcongr
  obtain ⟨s, hst⟩ := exists_seq_tendsto (atTop : Filter (Finset w))
  have hlim : ∀ ω, Tendsto (fun n => ENNReal.ofReal ((∑ j ∈ s n, ⟪a ω, b j⟫_ℝ ^ 2) ^ m)) atTop
      (𝓝 (ENNReal.ofReal (‖a ω‖ ^ (2 * m)))) := fun ω => by
    have h4 : HasSum (fun j => ⟪a ω, b j⟫_ℝ ^ 2) (‖a ω‖ ^ 2) := by
      have := b.hasSum_inner_mul_inner (a ω) (a ω)
      rw [real_inner_self_eq_norm_sq] at this
      refine this.congr_fun fun j => ?_
      rw [real_inner_comm (a ω) (b j), sq]
    rw [pow_mul]
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((h4.comp hst).pow m)
  have h5 : ∫⁻ ω, ENNReal.ofReal (‖a ω‖ ^ (2 * m)) ∂μ ≤
      ENNReal.ofReal (c * (C * ∑' j, r j) ^ m) := by
    calc _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal ((∑ j ∈ s n, ⟪a ω, b j⟫_ℝ ^ 2) ^ m)) atTop ∂μ :=
          lintegral_congr fun ω => (hlim ω).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ s n, ⟪a ω, b j⟫_ℝ ^ 2) ^ m) ∂μ) atTop :=
          lintegral_liminf_le fun n => ((Finset.measurable_fun_sum _ fun j _ =>
            (ham (b j)).pow_const 2).pow_const m).ennreal_ofReal
      _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun x hx => by
          obtain ⟨n, hn⟩ := hx.exists
          exact hn.trans (h1 _)
  have h6 : Integrable (fun ω => ‖a ω‖ ^ (2 * m)) μ :=
    ⟨(hsm.norm.pow _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => by positivity)).mpr
        (h5.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨h6, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h6 (Eventually.of_forall fun _ => by positivity)] at h5
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h5

end StatMech.RandomFunctional
