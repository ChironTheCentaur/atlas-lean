/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.PredictionBoundProof

/-!
# Limit fields of the critical 3D Ising model are positively correlated on all tests

For every limit field `X` of the critical nearest-neighbour Ising model on `ℤ³`, along every
sequence of scales, and for all nonnegative tests `f, g` supported in a fixed box,
`c (∫ f) (∫ g) ≤ 𝔼[X f X g]` with `c > 0` depending on the box only (`covariance_ge`). In particular
the covariance is positive for every pair of nonzero nonnegative tests (`covariance_pos`).

In the terms of `SpreadDichotomy`, `critical_chi_growth` says that in dimension three the
susceptibility grows at every scale, so the white-noise case
`IsFieldLimit.covariance_eq_of_not_grows` does not occur.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology Finset
open StatMech.Lattice StatMech.Ising.Triviality
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law
open StatMech.Ising.Scaling.Contact
open StatMech.Ising.Scaling.AngularInduction (two_lt_three)

/-- Lower bound for the covariance of every limit field: one constant for each box. -/
theorem covariance_ge (A : ℕ) (hA : 1 ≤ A) : ∃ c : ℝ, 0 < c ∧
    ∀ {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)}, IsFieldLimit φ μ → Tendsto φ atTop atTop →
      ∀ f g : Test 3, (∀ y, 0 ≤ f y) → (∀ y, 0 ≤ g y) → SupportedIn (A : ℝ) f →
        SupportedIn (A : ℝ) g →
        c * ((∫ y, f y) * ∫ y, g y) ≤ ∫ X, X f * X g ∂(μ : Measure (Test 3 → ℝ)) := by
  obtain ⟨c, hc, h⟩ := critical_cube_mul_axis_ge
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  refine ⟨c / (6 * A) ^ 3, by positivity, fun {φ μ} hμ hφ f g hf0 hg0 hf hg => ?_⟩
  have t1 := hμ.tendsto_covariance two_lt_three hφ hf hg
  have t2 := (((tendsto_riemann f.continuous hf).comp hφ).mul
    ((tendsto_riemann g.continuous hg).comp hφ)).const_mul (c / (6 * A : ℝ) ^ 3)
  refine le_of_tendsto_of_tendsto t2 t1 ?_
  filter_upwards [hφ.eventually_ge_atTop 1] with j hn
  set n := φ j
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hχ : 0 < chi 3 n := chi_pos two_lt_three n
  have hker : ∀ x ∈ symBox 3 (A * n), ∀ y ∈ symBox 3 (A * n),
      c / (6 * A : ℝ) ^ 3 * (chi 3 n / (n : ℝ) ^ 3) ≤ critG 3 (x - y) := fun x hx y hy => by
    have hm : 1 ≤ 6 * A * n := Nat.mul_pos (by omega) hn
    have h1 := h (6 * A * n) hm
    have h2 : chi 3 n ≤ chi 3 (6 * A * n) := 
      chi_mono two_lt_three (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : axisG (6 * A * n) ≤ critG 3 (x - y) := by
      refine axisAt_le_twoPoint betaC_three_nonneg ?_
      have a := mem_symBox.mp hx; have b := mem_symBox.mp hy
      have key : ∀ i, |(x - y) i| ≤ 2 * ((A * n : ℕ) : ℤ) := fun i => by
        have a := abs_le.mp (a i); have b := abs_le.mp (b i)
        rw [Pi.sub_apply, abs_le]; constructor <;> omega
      have := key 0; have := key 1; have := key 2
      have e : ((6 * A * n : ℕ) : ℤ) = 6 * ((A * n : ℕ) : ℤ) := by push_cast; ring
      rw [e]; omega
    refine le_trans ?_ h3
    have h4 := (mul_le_mul_of_nonneg_left h2 hc.le).trans h1
    push_cast at h4
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    calc c * chi 3 n ≤ _ := h4
      _ = _ := by ring
  change c / (6 * A : ℝ) ^ 3 * ((((n : ℝ) ^ 3)⁻¹ * ∑ x ∈ symBox 3 (A * n), f (scalePt n x)) *
      (((n : ℝ) ^ 3)⁻¹ * ∑ x ∈ symBox 3 (A * n), g (scalePt n x))) ≤
    fieldMoment 3 n 2 (fun _ => A) ![⇑f, ⇑g]
  rw [fieldMoment_two_eq two_lt_three, pow_fieldNorm_sq,
    le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 3 * boxSum (critG 3) n)]
  simp only [testWeights, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc _ = (∑ x ∈ symBox 3 (A * n), f (scalePt n x)) * (∑ y ∈ symBox 3 (A * n), g (scalePt n y)) *
        (c / (6 * A : ℝ) ^ 3 * (chi 3 n / (n : ℝ) ^ 3)) := by
        change _ * ((n : ℝ) ^ 3 * chi 3 n) = _
        field_simp
    _ = ∑ x ∈ symBox 3 (A * n), ∑ y ∈ symBox 3 (A * n), f (scalePt n x) * g (scalePt n y) *
        (c / (6 * A : ℝ) ^ 3 * (chi 3 n / (n : ℝ) ^ 3)) := by
        rw [sum_mul_sum, sum_mul]
        exact sum_congr rfl fun x _ => by rw [sum_mul]
    _ ≤ _ := sum_le_sum fun x hx => sum_le_sum fun y hy =>
        mul_le_mul_of_nonneg_left (hker x hx y hy) (mul_nonneg (hf0 _) (hg0 _))

/-- **Every** two nonzero nonnegative tests are positively correlated under **every** limit
field. -/
theorem covariance_pos {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)} (hμ : IsFieldLimit φ μ)
    (hφ : Tendsto φ atTop atTop) (f g : Test 3) (hf0 : ∀ y, 0 ≤ f y) (hg0 : ∀ y, 0 ≤ g y)
    (hf : f ≠ 0) (hg : g ≠ 0) : 0 < ∫ X, X f * X g ∂(μ : Measure (Test 3 → ℝ)) := by
  obtain ⟨c, hc, h⟩ := covariance_ge (tbox f + tbox g)
    ((one_le_tbox f).trans (Nat.le_add_right _ _))
  have pos : ∀ f : Test 3, (∀ y, 0 ≤ f y) → f ≠ 0 → 0 < ∫ y, f y := fun f h0 hne =>
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero f.hasCompactSupport h0
      (x := (DFunLike.ne_iff.mp hne).choose) (DFunLike.ne_iff.mp hne).choose_spec
  refine lt_of_lt_of_le (mul_pos hc (mul_pos (pos f hf0 hf) (pos g hg0 hg))) (h hμ hφ f g hf0 hg0
    ((supportedIn_tbox f).mono ?_) ((supportedIn_tbox g).mono ?_))
  · push_cast; linarith [(tbox g).cast_nonneg (α := ℝ)]
  · push_cast; linarith [(tbox f).cast_nonneg (α := ℝ)]

end StatMech.Ising.Scaling.Field
