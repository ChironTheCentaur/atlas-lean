/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.SlidingScaleBound
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldOS
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LipschitzCovariance

/-!
# Decay of Correlations of the Limit Field

Let `X` be a limit field of the critical Ising model, along any sequence of scales.

* `IsFieldLimit.abs_cov_le`: for `G`, `H` bounded and Lipschitz (constants `L`, `L'` for the `ℓ¹`
  distance), the covariance of `G (X f₁, …, X f_k)` and `H (X g₁, …, X g_l)` is at most
  `L L' 𝔼[X (∑ |f_i|) X (∑ |g_j|)]` in absolute value. This is Newman's covariance inequality
  (`LipschitzCovariance`), so all joint laws are controlled by the two-point function.
* `exists_covariance_le` (`d = 3`): there is a constant `K` such that for **every** limit field and
  all tests with supports at distance at least `r ≥ 1`, `|𝔼[X f X g]| ≤ (K / r) ∫ |f| ∫ |g|`. The
  input is the sliding-scale infrared bound `χ_m ≤ C (m / n)² χ_n` for `n ≤ m`, together with
  `m³ G(z) ≤ 27 χ_m` for `‖z‖_∞ ≥ m`.
* `exists_cov_le` (`d = 3`): the two together, a rate `K / r` for the joint laws.

Distances are in the sup norm of `ℝ³`. The rate `1 / r` is an upper bound only; nothing is said here
about the true rate of decay.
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

/-! ## The sum of the absolute values of tests -/

/-- A common box radius of finitely many tests. -/
lemma exists_common_box {k : ℕ} (f : Fin k → Test d) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ i, SupportedIn (A : ℝ) (f i) :=
  exists_supportedIn (f := fun i => ⇑(f i)) fun i => (f i).hasCompactSupport

lemma supportedIn_sum_abs {k : ℕ} {f : Fin k → Test d} {A : ℝ} (h : ∀ i, SupportedIn A (f i)) :
    SupportedIn A fun y => ∑ i, |f i y| := fun y hy => by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hy
  exact h i y (abs_ne_zero.mp hi)

/-- The test `∑_i |f_i|`. -/
noncomputable def sumAbs {k : ℕ} (f : Fin k → Test d) : Test d where
  toFun y := ∑ i, |f i y|
  continuous_toFun := continuous_finsetSum _ fun i _ => (f i).continuous.abs
  hasCompactSupport' :=
    hasCompactSupport_of_supportedIn (supportedIn_sum_abs (exists_common_box f).choose_spec.2)

lemma sumAbs_apply {k : ℕ} (f : Fin k → Test d) (y : Fin d → ℝ) :
    sumAbs f y = ∑ i, |f i y| := rfl

lemma sumAbs_nonneg {k : ℕ} (f : Fin k → Test d) (y : Fin d → ℝ) : 0 ≤ sumAbs f y := by
  rw [sumAbs_apply]; exact sum_nonneg fun _ _ => abs_nonneg _

lemma exists_of_sumAbs_ne_zero {k : ℕ} {f : Fin k → Test d} {y : Fin d → ℝ}
    (h : sumAbs f y ≠ 0) : ∃ i, f i y ≠ 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (sumAbs_apply f y ▸ h)
  exact ⟨i, abs_ne_zero.mp hi⟩

/-! ## Newman's inequality for the limit field -/

/-- A function of finitely many reals that is Lipschitz for the `ℓ¹` distance. -/
def LipOne {k : ℕ} (L : ℝ) (G : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ u v, |G u - G v| ≤ L * ∑ i, |u i - v i|

lemma smeared_eq_sum {n A : ℕ} (hn : 1 ≤ n) {f : Test d} (hs : SupportedIn (A : ℝ) f)
    (ω : ConfigSpace (Site d)) :
    smeared n f ω = ∑ x ∈ symBox d (A * n), f (scalePt n x) / fieldNorm d n * spin ω x := by
  rw [smeared_eq hn hs, latticeField, rescaledSum, latticeWeighted, sum_div]
  exact sum_congr rfl fun x _ => by rw [testWeights]; ring

lemma lipschitz_smeared {n A k : ℕ} (hn : 1 ≤ n) {f : Fin k → Test d}
    (hs : ∀ i, SupportedIn (A : ℝ) (f i)) {L : ℝ} (hL : 0 ≤ L) {G : (Fin k → ℝ) → ℝ}
    (hG : LipOne L G) (ω ω' : ConfigSpace (Site d)) :
    |G (fun i => smeared n (f i) ω) - G (fun i => smeared n (f i) ω')| ≤
      ∑ x ∈ symBox d (A * n), L * (sumAbs f (scalePt n x) / fieldNorm d n) *
        |spin ω x - spin ω' x| := by
  have hN : 0 ≤ fieldNorm d n := Real.sqrt_nonneg _
  refine (hG _ _).trans ?_
  have h1 : ∀ i, |smeared n (f i) ω - smeared n (f i) ω'| ≤ ∑ x ∈ symBox d (A * n),
      |f i (scalePt n x)| / fieldNorm d n * |spin ω x - spin ω' x| := fun i => by
    rw [smeared_eq_sum hn (hs i), smeared_eq_sum hn (hs i), ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => ?_)
    rw [← mul_sub, abs_mul, abs_div, abs_of_nonneg hN]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h1 i) hL).trans_eq ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul, ← sum_div, sumAbs_apply, mul_assoc]

/-- Newman's inequality for the smeared lattice field. -/
theorem critFree_abs_cov_le {n k l : ℕ} (hn : 1 ≤ n) (f : Fin k → Test d) (g : Fin l → Test d)
    {L L' : ℝ} (hL : 0 ≤ L) (hL' : 0 ≤ L') {G : (Fin k → ℝ) → ℝ} {H : (Fin l → ℝ) → ℝ}
    (hGc : Continuous G) (hHc : Continuous H) (hG : LipOne L G) (hH : LipOne L' H) :
    |∫ ω, G (fun i => smeared n (f i) ω) * H (fun j => smeared n (g j) ω) ∂(critFree d) -
        (∫ ω, G (fun i => smeared n (f i) ω) ∂(critFree d)) *
          ∫ ω, H (fun j => smeared n (g j) ω) ∂(critFree d)| ≤
      L * L' * ∫ ω, smeared n (sumAbs f) ω * smeared n (sumAbs g) ω ∂(critFree d) := by
  obtain ⟨A, -, hA⟩ := exists_common_box f
  obtain ⟨B, -, hB⟩ := exists_common_box g
  have key := freeState_abs_cov_le (betaC_nonneg d)
    (hGc.comp (continuous_pi fun i => continuous_smeared hn (f i)))
    (hHc.comp (continuous_pi fun i => continuous_smeared hn (g i)))
    (lipschitz_smeared hn hA hL hG) (lipschitz_smeared hn hB hL' hH)
  refine key.trans_eq ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  beta_reduce
  rw [smeared_eq_sum hn (f := sumAbs f) (supportedIn_sum_abs hA),
    smeared_eq_sum hn (f := sumAbs g) (supportedIn_sum_abs hB),
    mul_mul_mul_comm, mul_sum _ _ L, mul_sum _ _ L']
  simp only [mul_assoc]

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test d → ℝ)}

/-- **Newman's covariance inequality for the limit field**, along any scales: the covariance of
bounded Lipschitz functions of the field is controlled by the two-point function. -/
theorem IsFieldLimit.abs_cov_le (h : IsFieldLimit φ μ) (hd : 2 < d) (hφ : Tendsto φ atTop atTop)
    {k l : ℕ} (f : Fin k → Test d) (g : Fin l → Test d) {L L' : ℝ} (hL : 0 ≤ L) (hL' : 0 ≤ L')
    (G : (Fin k → ℝ) →ᵇ ℝ) (H : (Fin l → ℝ) →ᵇ ℝ) (hG : LipOne L G) (hH : LipOne L' H) :
    |∫ X, G (fun i => X (f i)) * H (fun j => X (g j)) ∂(μ : Measure (Test d → ℝ)) -
        (∫ X, G (fun i => X (f i)) ∂(μ : Measure (Test d → ℝ))) *
          ∫ X, H (fun j => X (g j)) ∂(μ : Measure (Test d → ℝ))| ≤
      L * L' * ∫ X, X (sumAbs f) * X (sumAbs g) ∂(μ : Measure (Test d → ℝ)) := by
  let P : (Fin (k + l) → ℝ) →ᵇ ℝ :=
    G.compContinuous ⟨fun v i => v (Fin.castAdd l i), by fun_prop⟩ *
      H.compContinuous ⟨fun v i => v (Fin.natAdd k i), by fun_prop⟩
  have e : ∀ Y : Test d → ℝ, P (fun i => Y (Fin.append f g i)) =
      G (fun i => Y (f i)) * H (fun j => Y (g j)) := fun Y => by
    change G _ * H _ = _
    simp only [ContinuousMap.coe_mk, Fin.append_left, Fin.append_right]
  have t0 := h _ (Fin.append f g) P
  simp only [fun n ω => e fun t => smeared (φ n) t ω, e] at t0
  have t1 := ((t0.sub ((h k f G).mul (h l g H))).abs)
  have t2 := (h.tendsto_moment hd hφ ![sumAbs f, sumAbs g]).const_mul (L * L')
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at t2
  refine le_of_tendsto_of_tendsto t1 t2 ?_
  filter_upwards [hφ.eventually_ge_atTop 1] with n hn
  exact critFree_abs_cov_le hn f g hL hL' G.continuous H.continuous hG hH

/-! ## Decay of the two-point function in three dimensions -/

/-- The rescaled two-point function decays at least like `1 / r`: for `‖z‖_∞ ≥ m ≥ n` one has
`G(z) ≤ K χ_n / (n² m)`. -/
theorem exists_critG_le : ∃ K : ℝ, 0 < K ∧ ∀ (z : Site 3) (n m : ℕ) (i : Fin 3), 1 ≤ n → n ≤ m →
    (m : ℤ) ≤ |z i| → critG 3 z ≤ K * chi 3 n / ((n : ℝ) ^ 2 * m) := by
  obtain ⟨C, hC, h⟩ := Infrared.SlidingScale.sliding_scale_infrared_bound_critical (d := 3) le_rfl
  refine ⟨27 * C, by positivity, fun z n m i hn hnm hi => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hn.trans hnm
  have h1 := critG_mul_cube_le (le_refl m) hi
  have h2 := h n m hn hnm
  rw [div_le_iff₀ (by positivity)] at h2
  rw [le_div_iff₀ (by positivity)]
  have h3 : (m : ℝ) ^ 3 * critG 3 z ≤ 27 * (C * (chi 3 n / (n : ℝ) ^ 2) * (m : ℝ) ^ 2) :=
    h1.trans (by linarith)
  have h4 : 27 * (C * (chi 3 n / (n : ℝ) ^ 2) * (m : ℝ) ^ 2) =
      (27 * C * chi 3 n) / (n : ℝ) ^ 2 * (m : ℝ) ^ 2 := by ring
  rw [h4, show (m : ℝ) ^ 3 * critG 3 z = (critG 3 z * m) * (m : ℝ) ^ 2 by ring] at h3
  have h5 := le_of_mul_le_mul_right h3 (by positivity)
  rw [le_div_iff₀ (by positivity)] at h5
  linarith

/-- **Decay of the two-point function of every limit field** (`d = 3`): with one constant `K` for
all limit fields, `|𝔼[X f X g]| ≤ (K / r) ∫ |f| ∫ |g|` for tests with supports at distance at least
`r ≥ 1`. -/
theorem exists_covariance_le : ∃ K : ℝ, 0 < K ∧ ∀ {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)},
    IsFieldLimit φ μ → Tendsto φ atTop atTop → ∀ (f g : Test 3) (r : ℝ), 1 ≤ r →
      (∀ y z, f y ≠ 0 → g z ≠ 0 → r ≤ ‖y - z‖) →
      |∫ X, X f * X g ∂(μ : Measure (Test 3 → ℝ))| ≤ K / r * ((∫ y, |f y|) * ∫ y, |g y|) := by
  obtain ⟨K, hK, hG⟩ := exists_critG_le
  refine ⟨2 * K, by positivity, fun {φ μ} h hφ f g r hr hsep => ?_⟩
  set A := tbox f + tbox g
  have hf : SupportedIn (A : ℝ) f := (supportedIn_tbox f).mono (by
    simp only [A]; push_cast; linarith [(tbox g).cast_nonneg (α := ℝ)])
  have hg : SupportedIn (A : ℝ) g := (supportedIn_tbox g).mono (by
    simp only [A]; push_cast; linarith [(tbox f).cast_nonneg (α := ℝ)])
  have hf' : SupportedIn (A : ℝ) fun y => |f y| := fun y hy => hf y (abs_ne_zero.mp hy)
  have hg' : SupportedIn (A : ℝ) fun y => |g y| := fun y hy => hg y (abs_ne_zero.mp hy)
  have t1 := (h.tendsto_covariance two_lt_three hφ hf hg).abs
  have t2 := (((tendsto_riemann f.continuous.abs hf').comp hφ).mul
    ((tendsto_riemann g.continuous.abs hg').comp hφ)).const_mul (2 * K / r)
  refine le_of_tendsto_of_tendsto t1 t2 ?_
  filter_upwards [hφ.eventually_ge_atTop 2] with j hj
  set n := φ j
  have hn : 1 ≤ n := by omega
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hj
  have hn0 : (0 : ℝ) < n := by linarith
  have hr0 : 0 < r := by linarith
  have hχ : 0 < chi 3 n := chi_pos two_lt_three n
  set m := ⌊r * n⌋₊
  have hm1 : n ≤ m := Nat.le_floor (by nlinarith)
  have hm2 : r * n / 2 ≤ m := by
    have := Nat.lt_floor_add_one (r * n)
    have h2 : 2 ≤ r * n := by nlinarith
    change r * n < m + 1 at this
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hn.trans hm1
  -- the kernel between the two supports
  have hker : ∀ x y : Site 3, |f (scalePt n x) * g (scalePt n y) * critG 3 (x - y)| ≤
      |f (scalePt n x)| * |g (scalePt n y)| * (2 * K / r * (chi 3 n / (n : ℝ) ^ 3)) := fun x y => by
    rw [abs_mul, abs_mul]
    by_cases hx : f (scalePt n x) = 0
    · simp [hx]
    by_cases hy : g (scalePt n y) = 0
    · simp [hy]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_of_nonneg (critG_nonneg (by norm_num) _)]
    have hdist := hsep _ _ hx hy
    obtain ⟨i, hi⟩ : ∃ i, r ≤ |scalePt n x i - scalePt n y i| := by
      by_contra! hc
      exact absurd ((pi_norm_lt_iff hr0).mpr fun i => hc i) (not_lt.mpr hdist)
    have hi' : (m : ℤ) ≤ |(x - y) i| := by
      have h1 : r * n ≤ ((|(x - y) i| : ℤ) : ℝ) := by
        simp only [scalePt, ← sub_div, abs_div, abs_of_pos hn0, le_div_iff₀ hn0] at hi
        simpa using hi
      have h2 : (m : ℝ) ≤ ((|(x - y) i| : ℤ) : ℝ) := (Nat.floor_le (by positivity)).trans h1
      exact_mod_cast h2
    refine (hG _ n m i hn hm1 hi').trans ?_
    have h1 : 0 < r * n / 2 := by positivity
    calc K * chi 3 n / ((n : ℝ) ^ 2 * m) ≤ K * chi 3 n / ((n : ℝ) ^ 2 * (r * n / 2)) := by gcongr
      _ = 2 * K / r * (chi 3 n / (n : ℝ) ^ 3) := by field_simp
  change |fieldMoment 3 n 2 (fun _ => A) ![⇑f, ⇑g]| ≤ 2 * K / r *
    ((((n : ℝ) ^ 3)⁻¹ * ∑ x ∈ symBox 3 (A * n), |f (scalePt n x)|) *
      (((n : ℝ) ^ 3)⁻¹ * ∑ x ∈ symBox 3 (A * n), |g (scalePt n x)|))
  rw [fieldMoment_two_eq two_lt_three, pow_fieldNorm_sq, abs_div,
    abs_of_pos (by positivity : 0 < (n : ℝ) ^ 3 * boxSum (critG 3) n), div_le_iff₀ (by positivity)]
  simp only [testWeights, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc _ ≤ ∑ x ∈ symBox 3 (A * n), ∑ y ∈ symBox 3 (A * n), |f (scalePt n x)| *
        |g (scalePt n y)| * (2 * K / r * (chi 3 n / (n : ℝ) ^ 3)) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => hker x y))
    _ = (∑ x ∈ symBox 3 (A * n), |f (scalePt n x)|) * (∑ y ∈ symBox 3 (A * n), |g (scalePt n y)|) *
        (2 * K / r * (chi 3 n / (n : ℝ) ^ 3)) := by
        rw [sum_mul_sum, sum_mul]
        exact sum_congr rfl fun x _ => by rw [sum_mul]
    _ = _ := by
        change _ = _ * ((n : ℝ) ^ 3 * chi 3 n)
        field_simp

/-- **Decay of correlations for the joint laws of every limit field** (`d = 3`), with a rate: with
one constant `K` for all limit fields, bounded Lipschitz functions of the field on two regions at
distance at least `r ≥ 1` have covariance at most `(K / r) L L' ∫ ∑ |f_i| ∫ ∑ |g_j|`. -/
theorem exists_cov_le : ∃ K : ℝ, 0 < K ∧ ∀ {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)},
    IsFieldLimit φ μ → Tendsto φ atTop atTop → ∀ {k l : ℕ} (f : Fin k → Test 3)
      (g : Fin l → Test 3) (r : ℝ), 1 ≤ r → (∀ i j y z, f i y ≠ 0 → g j z ≠ 0 → r ≤ ‖y - z‖) →
      ∀ {L L' : ℝ}, 0 ≤ L → 0 ≤ L' → ∀ (G : (Fin k → ℝ) →ᵇ ℝ) (H : (Fin l → ℝ) →ᵇ ℝ),
      LipOne L G → LipOne L' H →
      |∫ X, G (fun i => X (f i)) * H (fun j => X (g j)) ∂(μ : Measure (Test 3 → ℝ)) -
          (∫ X, G (fun i => X (f i)) ∂(μ : Measure (Test 3 → ℝ))) *
            ∫ X, H (fun j => X (g j)) ∂(μ : Measure (Test 3 → ℝ))| ≤
        L * L' * (K / r * ((∫ y, ∑ i, |f i y|) * ∫ y, ∑ j, |g j y|)) := by
  obtain ⟨K, hK, hcov⟩ := exists_covariance_le
  refine ⟨K, hK, fun {φ μ} h hφ {k l} f g r hr hsep {L L'} hL hL' G H hG hH => ?_⟩
  refine (h.abs_cov_le two_lt_three hφ f g hL hL' G H hG hH).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hL hL'))
  refine (le_abs_self _).trans ((hcov h hφ (sumAbs f) (sumAbs g) r hr fun y z hy hz => ?_).trans_eq
    ?_)
  · obtain ⟨i, hi⟩ := exists_of_sumAbs_ne_zero hy
    obtain ⟨j, hj⟩ := exists_of_sumAbs_ne_zero hz
    exact hsep i j y z hi hj
  · simp only [abs_of_nonneg (sumAbs_nonneg _ _)]
    rfl

end StatMech.Ising.Scaling.Field
