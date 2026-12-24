/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.BubbleUrsell
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# A bubble bound along a sequence of scales makes its limit fields non-Gaussian

Let `X` be a limit field of the critical Ising model on `ℤ³` along the scales `φ`. If the bubble
bound `n³ ∑_{‖x‖_∞ ≤ n} G(x)² ≤ C χ_n²` holds at infinitely many of the scales `n = φ j`, then

  `c (∫ f)⁴ ≤ 3 (𝔼 X(f)²)² - 𝔼 X(f)⁴`

for every nonnegative test `f` supported in a fixed box, with `c > 0` depending only on the box and
on `C` (`exists_fourth_cumulant_le`). Hence `X(f)` is not Gaussian for any nonzero nonnegative `f`
(`not_isGaussian_of_bubbleBound`).

The bubble bound is a **hypothesis** here. It is not proved in this library, at any sequence of
scales, and nothing is claimed about scales where it fails.

T. C. Huang (Hexagon preprint 2612.01421v1, not refereed) states a theorem of this kind with no
hypothesis, along a sequence of scales. The part of that argument for the scales where the bubble
bound may fail is not formalized here.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology Finset ProbabilityTheory
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law
open StatMech.Ising.Scaling.Contact StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.AngularInduction (two_lt_three)

/-! ## The fourth moment of the lattice field -/

/-- The fourth moment of the lattice field as a sum of four-spin correlations. -/
lemma fieldMoment_four_eq (n A : ℕ) (f : (Fin 3 → ℝ) → ℝ) :
    fieldMoment 3 n 4 (fun _ => A) (fun _ => f) =
      (∑ x ∈ symBox 3 (A * n), ∑ y ∈ symBox 3 (A * n), ∑ z ∈ symBox 3 (A * n),
        ∑ w ∈ symBox 3 (A * n), testWeights n f x * testWeights n f y * testWeights n f z *
          testWeights n f w * fourCorr x y z w) / fieldNorm 3 n ^ 4 := by
  have hint : ∀ (c : ℝ) (x y z w : Site 3),
      Integrable (fun ω => c * (spin ω x * spin ω y * spin ω z * spin ω w)) (critFree 3) :=
    fun c x y z w => (freeState_integrable_of_continuous
      (continuous_spin_mul4 x y z w)).const_mul c
  have e : ∀ ω, ∏ i : Fin 4, latticeField 3 A n f ω =
      (∑ x ∈ symBox 3 (A * n), ∑ y ∈ symBox 3 (A * n), ∑ z ∈ symBox 3 (A * n),
        ∑ w ∈ symBox 3 (A * n), testWeights n f x * testWeights n f y * testWeights n f z *
          testWeights n f w * (spin ω x * spin ω y * spin ω z * spin ω w)) /
          fieldNorm 3 n ^ 4 := fun ω => by
    simp only [prod_const, card_univ, Fintype.card_fin, latticeField, rescaledSum, latticeWeighted,
      div_pow]
    congr 1
    rw [show ∀ s : ℝ, s ^ 4 = s * (s * (s * s)) from fun s => by ring]
    simp only [mul_sum, sum_mul]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
      sum_congr rfl fun w _ => by ring
  simp only [fieldMoment, e]
  rw [integral_div, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    integrable_finsetSum _ fun z _ => integrable_finsetSum _ fun w _ => hint _ x y z w]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ =>
    integrable_finsetSum _ fun w _ => hint _ x y z w]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun w _ => hint _ x y z w]
  refine sum_congr rfl fun z _ => ?_
  rw [integral_finsetSum _ fun w _ => hint _ x y z w]
  exact sum_congr rfl fun w _ => by rw [integral_const_mul, fourCorr]

/-- Three times the square of the second moment, minus the fourth, is the sum of the defects. -/
lemma sum_defect (Q : Finset (Site 3)) (u : Site 3 → ℝ) :
    ∑ x ∈ Q, ∑ y ∈ Q, ∑ z ∈ Q, ∑ w ∈ Q, u x * u y * u z * u w * defect x y z w =
      3 * (∑ x ∈ Q, ∑ y ∈ Q, u x * u y * critG 3 (x - y)) ^ 2 -
        ∑ x ∈ Q, ∑ y ∈ Q, ∑ z ∈ Q, ∑ w ∈ Q, u x * u y * u z * u w * fourCorr x y z w := by
  have h1 : (∑ x ∈ Q, ∑ y ∈ Q, u x * u y * critG 3 (x - y)) ^ 2 =
      ∑ x ∈ Q, ∑ y ∈ Q, ∑ z ∈ Q, ∑ w ∈ Q,
        u x * u y * u z * u w * (critG 3 (x - y) * critG 3 (z - w)) := by
    rw [sq, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun w _ => by ring
  have h2 : (∑ x ∈ Q, ∑ y ∈ Q, u x * u y * critG 3 (x - y)) ^ 2 =
      ∑ x ∈ Q, ∑ y ∈ Q, ∑ z ∈ Q, ∑ w ∈ Q,
        u x * u y * u z * u w * (critG 3 (x - z) * critG 3 (y - w)) := by
    rw [h1]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun w _ => by ring
  have h3 : (∑ x ∈ Q, ∑ y ∈ Q, u x * u y * critG 3 (x - y)) ^ 2 =
      ∑ x ∈ Q, ∑ y ∈ Q, ∑ z ∈ Q, ∑ w ∈ Q,
        u x * u y * u z * u w * (critG 3 (x - w) * critG 3 (y - z)) := by
    rw [h2]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun w _ => by ring
  rw [show ∀ s : ℝ, 3 * s = s + s + s from fun s => by ring]
  nth_rewrite 1 [h1]
  nth_rewrite 1 [h2]
  rw [h3]
  simp only [← sum_add_distrib, ← sum_sub_distrib, defect]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
    sum_congr rfl fun w _ => by ring

/-- The defect of the lattice field at one scale with a bubble bound. -/
lemma exists_fieldMoment_defect_ge (A : ℕ) {C : ℝ} (hC : 0 < C) : ∃ c : ℝ, 0 < c ∧
    ∀ n : ℕ, 1 ≤ n → BubbleBound C n → ∀ f : (Fin 3 → ℝ) → ℝ, (∀ y, 0 ≤ f y) →
      c * (((n : ℝ) ^ 3)⁻¹ * ∑ x ∈ symBox 3 (A * n), f (scalePt n x)) ^ 4 ≤
        3 * fieldMoment 3 n 2 (fun _ => A) ![f, f] ^ 2 -
          fieldMoment 3 n 4 (fun _ => A) (fun _ => f) := by
  obtain ⟨c, hc, h⟩ := exists_defect_ge A hC
  refine ⟨c, hc, fun n hn hB f hf => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hχ : 0 < chi 3 n := chi_pos two_lt_three n
  have hN : fieldNorm 3 n ^ 2 = (n : ℝ) ^ 3 * chi 3 n := pow_fieldNorm_sq n
  have hN4 : fieldNorm 3 n ^ 4 = ((n : ℝ) ^ 3 * chi 3 n) ^ 2 := by rw [← hN]; ring
  rw [fieldMoment_two_eq two_lt_three, fieldMoment_four_eq, div_pow, hN, hN4, ← mul_div_assoc,
    ← sub_div, le_div_iff₀ (by positivity)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← sum_defect]
  set Q := symBox 3 (A * n)
  set u := testWeights n f
  have hu : ∀ x, 0 ≤ u x := fun x => hf _
  calc _ = (∑ x ∈ Q, u x) * ((∑ x ∈ Q, u x) * ((∑ x ∈ Q, u x) * ∑ x ∈ Q, u x)) *
        (c * (chi 3 n / (n : ℝ) ^ 3) ^ 2) := by
        change c * (((n : ℝ) ^ 3)⁻¹ * ∑ x ∈ Q, u x) ^ 4 * _ = _
        field_simp
    _ = ∑ x ∈ Q, ∑ y ∈ Q, ∑ z ∈ Q, ∑ w ∈ Q, u x * u y * u z * u w *
        (c * (chi 3 n / (n : ℝ) ^ 3) ^ 2) := by
        simp only [mul_sum, sum_mul]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
          sum_congr rfl fun w _ => by ring
    _ ≤ _ := sum_le_sum fun x hx => sum_le_sum fun y hy => sum_le_sum fun z hz =>
        sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
          (h n hn hB ![x, y, z, w] fun i => by fin_cases i <;> assumption)
          (mul_nonneg (mul_nonneg (mul_nonneg (hu _) (hu _)) (hu _)) (hu _))

/-! ## The limit field -/

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)}

lemma IsFieldLimit.tendsto_fourth (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop) {A : ℕ}
    {f : Test 3} (hf : SupportedIn (A : ℝ) f) :
    Tendsto (fun j => fieldMoment 3 (φ j) 4 (fun _ => A) (fun _ => ⇑f)) atTop
      (𝓝 (∫ X, X f ^ 4 ∂(μ : Measure (Test 3 → ℝ)))) := by
  have t := h.tendsto_moment two_lt_three hφ (fun _ : Fin 4 => f)
  simp only [prod_const, card_univ, Fintype.card_fin] at t
  refine t.congr' ?_
  filter_upwards [hφ.eventually_ge_atTop 1] with j hj
  simp only [smeared_eq hj hf, fieldMoment, prod_const, card_univ, Fintype.card_fin]

/-- **The fourth cumulant of the limit field is negative** along scales with a bubble bound: one
constant for each box and each constant in the bubble bound. -/
theorem exists_fourth_cumulant_le (A : ℕ) {C : ℝ} (hC : 0 < C) : ∃ c : ℝ, 0 < c ∧
    ∀ {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)}, IsFieldLimit φ μ → Tendsto φ atTop atTop →
      (∃ᶠ j in atTop, BubbleBound C (φ j)) →
      ∀ f : Test 3, (∀ y, 0 ≤ f y) → SupportedIn (A : ℝ) f →
        c * (∫ y, f y) ^ 4 ≤ 3 * (∫ X, X f ^ 2 ∂(μ : Measure (Test 3 → ℝ))) ^ 2 -
          ∫ X, X f ^ 4 ∂(μ : Measure (Test 3 → ℝ)) := by
  obtain ⟨c, hc, h⟩ := exists_fieldMoment_defect_ge A hC
  refine ⟨c, hc, fun {φ μ} hμ hφ hB f hf0 hf => ?_⟩
  have t1 := ((((tendsto_riemann f.continuous hf).comp hφ).pow 4).const_mul c)
  have t2 := (((hμ.tendsto_covariance two_lt_three hφ hf hf).pow 2).const_mul 3).sub
    (hμ.tendsto_fourth hφ hf)
  simp only [← sq] at t2
  refine le_of_tendsto_of_tendsto_of_frequently t1 t2 ?_
  exact (hB.and_eventually (hφ.eventually_ge_atTop 1)).mono fun j hj =>
    h (φ j) hj.2 hj.1 f hf0

/-! ## Gaussian laws -/

/-- The fourth moment of a centred Gaussian law. -/
lemma integral_pow_four_gaussianReal (v : NNReal) :
    ∫ x, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have h := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v)
    (by simp [integrableExpSet_id_gaussianReal]) 4
  rw [mgf_id_gaussianReal] at h
  have e : (∫ x, x ^ 4 ∂(gaussianReal 0 v)) = (gaussianReal 0 v)[(id : ℝ → ℝ) ^ 4] := rfl
  rw [e, ← h]
  have hE : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (0 * t + v * t ^ 2 / 2))
      (v * t * Real.exp (0 * t + v * t ^ 2 / 2)) t := fun t => by
    have : HasDerivAt (fun t : ℝ => 0 * t + v * t ^ 2 / 2) (v * t) t := by
      have := ((hasDerivAt_id' t).const_mul 0).fun_add
        (((hasDerivAt_pow 2 t).const_mul (v : ℝ)).div_const 2)
      exact this.congr_deriv (by push_cast; ring)
    exact this.exp.congr_deriv (by ring)
  set E : ℝ → ℝ := fun t => Real.exp (0 * t + v * t ^ 2 / 2)
  have hv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (v : ℝ) * t) v t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (v : ℝ)
  have d1 : deriv E = fun t => v * t * E t := funext fun t => (hE t).deriv
  have d2 : deriv (fun t => v * t * E t) = fun t => (v + (v * t) ^ 2) * E t := funext fun t => by
    exact (((hv t).mul (hE t)).congr_deriv (by ring)).deriv
  have d3 : deriv (fun t => (v + (v * t) ^ 2) * E t) =
      fun t => (3 * v * (v * t) + (v * t) ^ 3) * E t := funext fun t => by
    have := (((hv t).fun_pow 2).const_add (v : ℝ)).mul (hE t)
    exact (this.congr_deriv (by push_cast; ring)).deriv
  have d4 : deriv (fun t => (3 * v * (v * t) + (v * t) ^ 3) * E t) 0 = 3 * (v : ℝ) ^ 2 := by
    have := (((hv 0).const_mul (3 * (v : ℝ))).fun_add ((hv 0).fun_pow 3)).mul (hE 0)
    refine (this.congr_deriv ?_).deriv
    simp [E]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, d1, d2, d3, d4]

/-- A centred Gaussian law has fourth moment three times the square of the second. -/
lemma integral_pow_four_of_isGaussian {ν : Measure ℝ} (hν : IsGaussian ν)
    (h0 : ∫ x, x ∂ν = 0) : ∫ x, x ^ 4 ∂ν = 3 * (∫ x, x ^ 2 ∂ν) ^ 2 := by
  have hlaw := hν.eq_gaussianReal
  rw [show ∫ x, id x ∂ν = 0 from h0] at hlaw
  set v := Var[id; ν].toNNReal
  have h2 : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
    rw [← variance_fun_id_gaussianReal (μ := 0) (v := v),
      variance_of_integral_eq_zero aemeasurable_id' integral_id_gaussianReal]
  rw [hlaw, integral_pow_four_gaussianReal, h2]

/-- **Conditional non-Gaussianity.** Let `X` be a limit field of the critical 3D Ising model along
the scales `φ`. If the bubble bound holds at infinitely many scales of `φ`, then `X(f)` is not
Gaussian, for every nonzero nonnegative test `f`. -/
theorem not_isGaussian_of_bubbleBound (hμ : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    (hB : ∃ C : ℝ, ∃ᶠ j in atTop, BubbleBound C (φ j)) {f : Test 3} (hf0 : ∀ y, 0 ≤ f y)
    (hf : f ≠ 0) : ¬ IsGaussian ((μ : Measure (Test 3 → ℝ)).map fun X => X f) := by
  intro hG
  obtain ⟨C, hB⟩ := hB
  obtain ⟨j, hj, hj1⟩ := (hB.and_eventually (hφ.eventually_ge_atTop 1)).exists
  obtain ⟨c, hc, h⟩ := exists_fourth_cumulant_le (tbox f) (hj.pos hj1)
  have h := h hμ hφ hB f hf0 (supportedIn_tbox f)
  have hpos : 0 < ∫ y, f y :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero f.hasCompactSupport hf0
      (x := (DFunLike.ne_iff.mp hf).choose) (DFunLike.ne_iff.mp hf).choose_spec
  have hm : Measurable fun X : Test 3 → ℝ => X f := measurable_pi_apply f
  have hodd : ∫ X, X f ∂(μ : Measure (Test 3 → ℝ)) = 0 := by
    have h1 := hμ.map_neg two_lt_three hφ
    have hn : Measurable fun (X : Test 3 → ℝ) (f : Test 3) => -X f :=
      Measurable.of_eval fun f => (measurable_pi_apply f).neg
    have h2 : ∫ X, X f ∂(μ : Measure (Test 3 → ℝ)) = ∫ X, -X f ∂(μ : Measure (Test 3 → ℝ)) := by
      conv_lhs => rw [← h1]
      exact integral_map hn.aemeasurable hm.aestronglyMeasurable
    rw [integral_neg] at h2
    linarith
  have hint : ∀ k : ℕ, ∫ x, x ^ k ∂((μ : Measure (Test 3 → ℝ)).map fun X => X f) =
      ∫ X, X f ^ k ∂(μ : Measure (Test 3 → ℝ)) := fun k =>
    integral_map hm.aemeasurable (continuous_pow k).aestronglyMeasurable
  have h4 := integral_pow_four_of_isGaussian hG (by simpa [hodd] using hint 1)
  rw [hint 4, hint 2] at h4
  have : 0 < c * (∫ y, f y) ^ 4 := by positivity
  linarith

end StatMech.Ising.Scaling.Field
