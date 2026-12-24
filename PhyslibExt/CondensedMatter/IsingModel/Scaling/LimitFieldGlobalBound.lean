/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldClustering
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.GaussianDomination

/-!
# Moments of the Limit Field, over All of Space

`exists_second_moment_le` (`d = 3`): there is a constant `K` such that for every limit field and
every test `f`,

  `𝔼[(X f)²] ≤ ∫ f² + K (∫ |f|)²`.

No box containing the support enters, unlike in the exponential moment bound of `LimitFieldLaw`. The
first term comes from pairs at distance at most one, whose correlations sum to at most `χ_n`; the
second from the pairs further apart, for which `n³ G(z) ≤ K χ_n` by the sliding-scale infrared
bound (`exists_critG_le`).

`exists_even_moment_le`: with the same constant, for every `m`,

  `𝔼[(X f)^(2m)] ≤ (2m - 1)!! (∫ f² + K (∫ |f|)²)^m`,

by the Gaussian domination of `GaussianDomination`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology Finset
open scoped BoundedContinuousFunction CompactlySupported
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.Contact
open StatMech.Ising.Scaling.AngularInduction

variable {d : ℕ}

/-- The critical two-point function, cut off outside the box of radius `n`. -/
noncomputable def nearG (d n : ℕ) (z : Site d) : ℝ := if z ∈ symBox d n then critG d z else 0

lemma nearG_nonneg (hd : 2 < d) (n : ℕ) (z : Site d) : 0 ≤ nearG d n z := by
  unfold nearG; split_ifs
  exacts [critG_nonneg (by omega) z, le_rfl]

lemma nearG_neg (hd : 2 < d) (n : ℕ) (z : Site d) : nearG d n (-z) = nearG d n z := by
  unfold nearG
  simp only [mem_symBox, Pi.neg_apply, abs_neg, criticalTwoPoint_even hd]

lemma sum_nearG_le (hd : 2 < d) (n : ℕ) (S : Finset (Site d)) (x : Site d) :
    ∑ y ∈ S, nearG d n (x - y) ≤ chi d n := by
  classical
  have h1 : ∑ y ∈ S, nearG d n (x - y) = ∑ z ∈ S.image (x - ·), nearG d n z :=
    (sum_image fun a _ b _ h => sub_right_injective h).symm
  rw [h1, chi, boxSum]
  unfold nearG
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.mp hz).2)
    fun z _ _ => critG_nonneg (by omega) z

/-- The quadratic form of the cut off kernel is at most `χ_n ∑ a²`. -/
lemma sum_nearG_quadratic_le (hd : 2 < d) (n : ℕ) (S : Finset (Site d)) (a : Site d → ℝ) :
    ∑ x ∈ S, ∑ y ∈ S, |a x| * |a y| * nearG d n (x - y) ≤ chi d n * ∑ x ∈ S, a x ^ 2 := by
  have h1 : ∀ x y, |a x| * |a y| * nearG d n (x - y) ≤
      a x ^ 2 / 2 * nearG d n (x - y) + a y ^ 2 / 2 * nearG d n (y - x) := fun x y => by
    rw [← nearG_neg hd n (y - x), neg_sub, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (nearG_nonneg hd _ _)
    nlinarith [sq_nonneg (|a x| - |a y|), sq_abs (a x), sq_abs (a y)]
  have h2 : ∀ x, ∑ y ∈ S, a x ^ 2 / 2 * nearG d n (x - y) ≤ a x ^ 2 / 2 * chi d n := fun x => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_nearG_le hd n S x) (by positivity)
  calc _ ≤ ∑ x ∈ S, ∑ y ∈ S, (a x ^ 2 / 2 * nearG d n (x - y) +
        a y ^ 2 / 2 * nearG d n (y - x)) := sum_le_sum fun x _ => sum_le_sum fun y _ => h1 x y
    _ = ∑ x ∈ S, ∑ y ∈ S, a x ^ 2 / 2 * nearG d n (x - y) +
        ∑ y ∈ S, ∑ x ∈ S, a y ^ 2 / 2 * nearG d n (y - x) := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun x y => a y ^ 2 / 2 * nearG d n (y - x))]
    _ ≤ ∑ x ∈ S, a x ^ 2 / 2 * chi d n + ∑ y ∈ S, a y ^ 2 / 2 * chi d n :=
      add_le_add (sum_le_sum fun x _ => h2 x) (sum_le_sum fun y _ => h2 y)
    _ = _ := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun x _ => by ring

/-- The critical two-point function: the near part, and a uniform bound for the rest. -/
lemma exists_critG_split : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ z : Site 3,
    critG 3 z ≤ nearG 3 n z + K * chi 3 n / (n : ℝ) ^ 3 := by
  obtain ⟨K, hK, h⟩ := exists_critG_le
  refine ⟨K, hK, fun n hn z => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hχ := chi_pos two_lt_three n
  unfold nearG
  split_ifs with hz
  · have : 0 ≤ K * chi 3 n / (n : ℝ) ^ 3 := by positivity
    linarith
  · rw [mem_symBox, not_forall] at hz
    obtain ⟨i, hi⟩ := hz
    refine (h z n n i hn le_rfl (not_le.mp hi).le).trans_eq ?_
    rw [zero_add]
    congr 1

/-- The bound on the lattice: `∑∑ |a_x| |a_y| G(x - y) ≤ χ_n ∑ a² + K (χ_n / n³) (∑ |a|)²`. -/
lemma exists_quadratic_le : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (S : Finset (Site 3))
    (a : Site 3 → ℝ), ∑ x ∈ S, ∑ y ∈ S, |a x| * |a y| * critG 3 (x - y) ≤
      (n : ℝ) ^ 3 * chi 3 n * (((n : ℝ) ^ 3)⁻¹ * ∑ x ∈ S, a x ^ 2 +
        K * (((n : ℝ) ^ 3)⁻¹ * ∑ x ∈ S, |a x|) ^ 2) := by
  obtain ⟨K, hK, h⟩ := exists_critG_split
  refine ⟨K, hK, fun n hn S a => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc _ ≤ ∑ x ∈ S, ∑ y ∈ S, (|a x| * |a y| * nearG 3 n (x - y) +
        |a x| * |a y| * (K * chi 3 n / (n : ℝ) ^ 3)) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (h n hn _) (by positivity)
    _ = ∑ x ∈ S, ∑ y ∈ S, |a x| * |a y| * nearG 3 n (x - y) +
        (∑ x ∈ S, |a x|) ^ 2 * (K * chi 3 n / (n : ℝ) ^ 3) := by
        simp only [sum_add_distrib]
        rw [sq, sum_mul_sum, sum_mul]
        exact congrArg _ (sum_congr rfl fun x _ => (sum_mul _ _ _).symm)
    _ ≤ chi 3 n * ∑ x ∈ S, a x ^ 2 + (∑ x ∈ S, |a x|) ^ 2 * (K * chi 3 n / (n : ℝ) ^ 3) := by
        gcongr
        exact sum_nearG_quadratic_le two_lt_three n S a
    _ = _ := by field_simp

/-- **The second moment of every limit field** (`d = 3`): with one constant `K` for all limit
fields, `𝔼[(X f)²] ≤ ∫ f² + K (∫ |f|)²`. -/
theorem exists_second_moment_le : ∃ K : ℝ, 0 < K ∧
    ∀ {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)}, IsFieldLimit φ μ →
      Tendsto φ atTop atTop → ∀ f : Test 3,
      ∫ X, X f ^ 2 ∂(μ : Measure (Test 3 → ℝ)) ≤ (∫ y, f y ^ 2) + K * (∫ y, |f y|) ^ 2 := by
  obtain ⟨K, hK, hq⟩ := exists_quadratic_le
  refine ⟨K, hK, fun {φ μ} h hφ f => ?_⟩
  have hf := supportedIn_tbox f
  set A := tbox f
  have hf' : SupportedIn (A : ℝ) fun y => |f y| := fun y hy => hf y (abs_ne_zero.mp hy)
  have hf2 : SupportedIn (A : ℝ) fun y => f y ^ 2 := fun y hy =>
    hf y fun h0 => hy (by simp [h0])
  have t1 := h.tendsto_covariance two_lt_three hφ hf hf
  simp only [← sq] at t1
  have t2 := ((tendsto_riemann (f.continuous.pow 2) hf2).comp hφ).add
    ((((tendsto_riemann f.continuous.abs hf').comp hφ).pow 2).const_mul K)
  refine le_of_tendsto_of_tendsto t1 t2 ?_
  filter_upwards [hφ.eventually_ge_atTop 1] with j hn
  have hn0 : (0 : ℝ) < φ j := by exact_mod_cast hn
  have hχ : 0 < chi 3 (φ j) := chi_pos two_lt_three _
  rw [fieldMoment_two_eq two_lt_three, pow_fieldNorm_sq, div_le_iff₀ (by positivity)]
  simp only [testWeights, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine le_trans ?_ ((hq (φ j) hn (symBox 3 (A * φ j)) fun x => f (scalePt (φ j) x)).trans_eq
    (mul_comm _ _))
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [← abs_mul]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (critG_nonneg (by norm_num) _)

/-- **Gaussian domination for the limit field**: `𝔼[(X f)^(2m)] ≤ (2m - 1)!! (𝔼[(X |f|)²])^m`. -/
theorem IsFieldLimit.even_moment_le {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test d → ℝ)}
    (h : IsFieldLimit φ μ) (hd : 2 < d) (hφ : Tendsto φ atTop atTop) (f : Test d) (m : ℕ) :
    ∫ X, X f ^ (2 * m) ∂(μ : Measure (Test d → ℝ)) ≤ ((2 * m - 1).doubleFactorial : ℝ) *
      (∫ X, X (sumAbs fun _ : Fin 1 => f) ^ 2 ∂(μ : Measure (Test d → ℝ))) ^ m := by
  have t1 := h.tendsto_moment hd hφ (k := 2 * m) fun _ => f
  have t2 := h.tendsto_moment hd hφ (k := 2) fun _ => sumAbs fun _ : Fin 1 => f
  simp only [prod_const, card_univ, Fintype.card_fin] at t1 t2
  refine le_of_tendsto_of_tendsto t1 ((t2.pow m).const_mul _) ?_
  filter_upwards [hφ.eventually_ge_atTop 1] with n hn
  have hs := supportedIn_tbox f
  have hs' : SupportedIn (tbox f : ℝ) (sumAbs fun _ : Fin 1 => f) :=
    supportedIn_sum_abs fun _ => hs
  have hN : 0 ≤ fieldNorm d (φ n) := Real.sqrt_nonneg _
  have key := integral_even_pow_le (d := d)
    (fun x : symBox d (tbox f * φ n) => f (scalePt (φ n) x) / fieldNorm d (φ n))
    (fun x => (x : Site d)) m
  simp only [smeared_eq_sum hn hs, smeared_eq_sum hn hs']
  have hsum : ∀ F : Site d → ℝ, ∑ x : symBox d (tbox f * φ n), F x =
      ∑ x ∈ symBox d (tbox f * φ n), F x := fun F => sum_coe_sort _ F
  have e1 : ∀ ω : ConfigSpace (Site d), ∑ x : symBox d (tbox f * φ n),
      f (scalePt (φ n) x) / fieldNorm d (φ n) * spin ω x = _ := fun ω =>
    hsum fun x => f (scalePt (φ n) x) / fieldNorm d (φ n) * spin ω x
  have e2 : ∀ ω : ConfigSpace (Site d), ∑ x : symBox d (tbox f * φ n),
      |f (scalePt (φ n) x)| / fieldNorm d (φ n) * spin ω x = _ := fun ω =>
    hsum fun x => |f (scalePt (φ n) x)| / fieldNorm d (φ n) * spin ω x
  simp only [e1, e2, abs_div, abs_of_nonneg hN] at key
  simpa only [sumAbs_apply, univ_unique, sum_singleton] using key

/-- **All even moments of every limit field** (`d = 3`), with one constant `K` for all limit
fields: `𝔼[(X f)^(2m)] ≤ (2m - 1)!! (∫ f² + K (∫ |f|)²)^m`. -/
theorem exists_even_moment_le : ∃ K : ℝ, 0 < K ∧
    ∀ {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)}, IsFieldLimit φ μ →
      Tendsto φ atTop atTop → ∀ (f : Test 3) (m : ℕ),
      ∫ X, X f ^ (2 * m) ∂(μ : Measure (Test 3 → ℝ)) ≤ ((2 * m - 1).doubleFactorial : ℝ) *
        ((∫ y, f y ^ 2) + K * (∫ y, |f y|) ^ 2) ^ m := by
  obtain ⟨K, hK, h2⟩ := exists_second_moment_le
  refine ⟨K, hK, fun {φ μ} h hφ f m => (h.even_moment_le two_lt_three hφ f m).trans ?_⟩
  have := h2 h hφ (sumAbs fun _ : Fin 1 => f)
  simp only [sumAbs_apply, univ_unique, sum_singleton, sq_abs, abs_abs] at this
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) this m)
    (by positivity)

end StatMech.Ising.Scaling.Field
