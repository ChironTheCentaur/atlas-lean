/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Randomized Kaczmarz and Sketching for Linear Tomography (Track V, rung V3)

Rows `a i` of a linear tomography system live in an arbitrary real inner product space `E`; data
are `b i = ⟪a i, z⟫ + r i` with exact solution `z` and noise `r`.

* `kaczStep a β x` is the Kaczmarz projection of `x` onto the hyperplane `⟪a, ·⟫ = β`.
* Rows are drawn independently with probability `prob a i = ‖a i‖² / ‖A‖_F²`. The expected squared
  error after `k` steps is the exact finite sum `expErr` over all index paths `Fin k → Fin m`,
  weighted by `∏ j, prob a (s j)` (`expErr_eq_sum_paths`; the weights form a probability
  distribution, `sum_pathWeight`).

## Main results

* `expected_step_le`: one step contracts the expected error by `1 - ‖Ae‖² / ‖A‖_F²`, plus
  `‖r‖² / ‖A‖_F²` for noise.
* `expErr_le` (Strohmer–Vershynin, with noise): if `σ ‖e‖² ≤ ‖Ae‖²` for every `e`, then
  `E ‖x_k - z‖² ≤ ρ^k ‖x₀ - z‖² + (∑_{j<k} ρ^j) ‖r‖² / ‖A‖_F²`, `ρ = 1 - σ / ‖A‖_F²`.
  Consistent systems: `strohmer_vershynin`; noise floor `‖r‖² / σ`: `expErr_le_noise_floor`;
  convergence: `expErr_tendsto_zero`.
* `exists_lowerFrame`: in finite dimension, full column rank gives some `σ > 0`.
* `stdBasis_expErr_eq`: for orthonormal rows the Strohmer–Vershynin bound is an equality.
* Deterministic sketching. A sketch `S : Matrix (Fin d) (Fin m) ℝ` acts on rows and data.
  If `S` is an `ε`-embedding of the range of `A` (`IsSubspaceEmbedding`), then the sketched system
  keeps the solution, has lower frame bound `(1-ε)² σ`, Frobenius norm at most `(1+ε)² ‖A‖_F²`,
  and randomized Kaczmarz on it contracts at rate `1 - ((1-ε)/(1+ε))² σ / ‖A‖_F²`
  (`Sketch.sketched_strohmer_vershynin`). Sketch-and-solve least squares has squared residual
  within `(1+ε)²/(1-ε)²` of optimal (`Sketch.sketch_solve_residual_le`), a sketched minimiser exists
  (`Sketch.exists_lsResid_minimizer`), and solutions of a sketched consistent system solve the
  original one (`Sketch.sketch_exact_recovery`).
* `Rademacher.rademacher_sketch_mean`: a random sign sketch is an isometry in expectation.

Distinct from Track R rung R4 (`LandweberKaczmarzMultiViewIterationND`, deterministic
loping Landweber–Kaczmarz with a discrepancy stop) and Track T rung T3 (CGLS / CGNE). The
probabilistic Johnson–Lindenstrauss lemma is `MathlibExt.Geometry.Euclidean.JohnsonLindenstrauss`
(non-linear map, point sets); a linear subspace embedding with high probability is not proved
here, it is the hypothesis `IsSubspaceEmbedding`.

Source: T. Strohmer and R. Vershynin, "A randomized Kaczmarz algorithm with exponential
convergence", J. Fourier Anal. Appl. 15 (2009) 262–278; D. Needell, "Randomized Kaczmarz solver
for noisy linear systems", BIT 50 (2010) 395–403; D. P. Woodruff, "Sketching as a tool for
numerical linear algebra", Found. Trends Theor. Comput. Sci. 10 (2014).
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND

open scoped RealInnerProductSpace
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-! ### The Kaczmarz projection -/

/-- Kaczmarz projection of `x` onto the hyperplane `⟪a, ·⟫ = β` (the identity when `a = 0`). -/
noncomputable def kaczStep (a : E) (β : ℝ) (x : E) : E :=
  x + ((β - ⟪a, x⟫) / ‖a‖ ^ 2) • a

/-- The Kaczmarz step lands on its hyperplane. -/
theorem inner_kaczStep {a : E} (ha : a ≠ 0) (β : ℝ) (x : E) : ⟪a, kaczStep a β x⟫ = β := by
  have h : ‖a‖ ^ 2 ≠ 0 := by positivity
  rw [kaczStep, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- Exact one-step error identity for data `⟪a, z⟫ + r` (valid also for `a = 0`). -/
theorem kaczStep_sub_sq (a x z : E) (r : ℝ) :
    ‖kaczStep a (⟪a, z⟫ + r) x - z‖ ^ 2 =
      ‖x - z‖ ^ 2 - ⟪a, x - z⟫ ^ 2 / ‖a‖ ^ 2 + r ^ 2 / ‖a‖ ^ 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [kaczStep]
  have h : ‖a‖ ^ 2 ≠ 0 := by positivity
  have hx : kaczStep a (⟪a, z⟫ + r) x - z = (x - z) + ((r - ⟪a, x - z⟫) / ‖a‖ ^ 2) • a := by
    rw [kaczStep, inner_sub_right]; abel_nf
  rw [hx, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm]
  field_simp
  ring

/-! ### Row-norm sampling -/

/-- Squared Frobenius norm `‖A‖_F² = ∑ i, ‖a i‖²`. -/
noncomputable def frob (a : Fin m → E) : ℝ := ∑ i, ‖a i‖ ^ 2

/-- Strohmer–Vershynin sampling probability `‖a i‖² / ‖A‖_F²`. -/
noncomputable def prob (a : Fin m → E) (i : Fin m) : ℝ := ‖a i‖ ^ 2 / frob a

/-- `‖A e‖² = ∑ i, ⟪a i, e⟫²`. -/
noncomputable def residSq (a : Fin m → E) (e : E) : ℝ := ∑ i, ⟪a i, e⟫ ^ 2

omit [InnerProductSpace ℝ E] in
theorem frob_nonneg (a : Fin m → E) : 0 ≤ frob a :=
  Finset.sum_nonneg fun _ _ => by positivity

omit [InnerProductSpace ℝ E] in
theorem prob_nonneg (a : Fin m → E) (i : Fin m) : 0 ≤ prob a i :=
  div_nonneg (by positivity) (frob_nonneg a)

omit [InnerProductSpace ℝ E] in
theorem sum_prob {a : Fin m → E} (hF : 0 < frob a) : ∑ i, prob a i = 1 := by
  simp only [prob]; rw [← Finset.sum_div]; exact div_self hF.ne'

theorem residSq_nonneg (a : Fin m → E) (e : E) : 0 ≤ residSq a e :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Cauchy–Schwarz: `‖A e‖² ≤ ‖A‖_F² ‖e‖²`. -/
theorem residSq_le (a : Fin m → E) (e : E) : residSq a e ≤ frob a * ‖e‖ ^ 2 := by
  rw [residSq, frob, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- One randomized Kaczmarz step in expectation (noisy data `b i = ⟪a i, z⟫ + r i`). -/
theorem expected_step_le {a : Fin m → E} (hF : 0 < frob a) (r : Fin m → ℝ) (x z : E) :
    ∑ i, prob a i * ‖kaczStep (a i) (⟪a i, z⟫ + r i) x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - residSq a (x - z) / frob a + (∑ i, r i ^ 2) / frob a := by
  have key : ∀ i, prob a i * ‖kaczStep (a i) (⟪a i, z⟫ + r i) x - z‖ ^ 2 ≤
      prob a i * ‖x - z‖ ^ 2 - ⟪a i, x - z⟫ ^ 2 / frob a + r i ^ 2 / frob a := by
    intro i
    rw [kaczStep_sub_sq, prob]
    rcases eq_or_ne (a i) 0 with h0 | h0
    · simp only [h0, norm_zero, inner_zero_left]
      have : 0 ≤ r i ^ 2 / frob a := div_nonneg (sq_nonneg _) hF.le
      simpa using this
    · have : ‖a i‖ ^ 2 ≠ 0 := by positivity
      apply le_of_eq; field_simp
  refine (Finset.sum_le_sum fun i _ => key i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_prob hF, one_mul,
    residSq, Finset.sum_div, Finset.sum_div]

/-- Equality in `expected_step_le` when every row is nonzero. -/
theorem expected_step_eq {a : Fin m → E} (hF : 0 < frob a) (ha : ∀ i, a i ≠ 0)
    (r : Fin m → ℝ) (x z : E) :
    ∑ i, prob a i * ‖kaczStep (a i) (⟪a i, z⟫ + r i) x - z‖ ^ 2 =
      ‖x - z‖ ^ 2 - residSq a (x - z) / frob a + (∑ i, r i ^ 2) / frob a := by
  have key : ∀ i, prob a i * ‖kaczStep (a i) (⟪a i, z⟫ + r i) x - z‖ ^ 2 =
      prob a i * ‖x - z‖ ^ 2 - ⟪a i, x - z⟫ ^ 2 / frob a + r i ^ 2 / frob a := by
    intro i
    have : ‖a i‖ ^ 2 ≠ 0 := by have := ha i; positivity
    have hF' := hF.ne'
    rw [kaczStep_sub_sq, prob]
    generalize ‖a i‖ ^ 2 = N at this ⊢
    generalize frob a = Fr at hF' ⊢
    field_simp
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sum_prob hF, one_mul, residSq, Finset.sum_div, Finset.sum_div]


/-! ### Expected error over random index paths -/

/-- Expected squared error after `k` randomized Kaczmarz steps from `x` (rows drawn i.i.d. with
probability `prob a`), defined by conditioning on the first index. -/
noncomputable def expErr (a : Fin m → E) (b : Fin m → ℝ) (z : E) : ℕ → E → ℝ
  | 0, x => ‖x - z‖ ^ 2
  | k + 1, x => ∑ i, prob a i * expErr a b z k (kaczStep (a i) (b i) x)

/-- The Kaczmarz iterate along an index path `s` (step `j` uses row `s j`). -/
noncomputable def iter (a : Fin m → E) (b : Fin m → ℝ) : (k : ℕ) → (Fin k → Fin m) → E → E
  | 0, _, x => x
  | k + 1, s, x => iter a b k (Fin.tail s) (kaczStep (a (s 0)) (b (s 0)) x)

/-- Probability of an index path. -/
noncomputable def pathWeight (a : Fin m → E) {k : ℕ} (s : Fin k → Fin m) : ℝ :=
  ∏ j, prob a (s j)

omit [InnerProductSpace ℝ E] in
/-- The path weights form a probability distribution on `Fin k → Fin m`. -/
theorem sum_pathWeight {a : Fin m → E} (hF : 0 < frob a) (k : ℕ) :
    ∑ s : Fin k → Fin m, pathWeight a s = 1 := by
  have h := Fintype.prod_sum (fun (_ : Fin k) (i : Fin m) => prob a i)
  simp only [pathWeight, ← h, sum_prob hF, Finset.prod_const_one]

/-- `expErr` is the expectation of `‖x_k - z‖²` over i.i.d. row-norm-weighted index paths. -/
theorem expErr_eq_sum_paths (a : Fin m → E) (b : Fin m → ℝ) (z : E) (k : ℕ) (x : E) :
    expErr a b z k x = ∑ s : Fin k → Fin m, pathWeight a s * ‖iter a b k s x - z‖ ^ 2 := by
  induction k generalizing x with
  | zero => simp [expErr, iter, pathWeight]
  | succ k ih =>
    rw [expErr, ← (Fin.consEquiv fun _ => Fin m).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Fin.consEquiv, pathWeight, iter, Fin.prod_univ_succ, Fin.tail_cons, mul_assoc]

/-! ### Strohmer–Vershynin -/

theorem le_frob_of_lowerFrame {a : Fin m → E} (hF : 0 < frob a) {σ : ℝ}
    (hσ : ∀ e, σ * ‖e‖ ^ 2 ≤ residSq a e) : σ ≤ frob a := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h; push Not at h; simp [frob, h] at hF
  have h1 := (hσ (a i)).trans (residSq_le a (a i))
  have : 0 < ‖a i‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_right h1 this

/-- **Randomized Kaczmarz with noise.** Data `b i = ⟪a i, z⟫ + r i`, lower frame bound
`σ ‖e‖² ≤ ‖Ae‖²`, rate `ρ = 1 - σ / ‖A‖_F²`. -/
theorem expErr_le {a : Fin m → E} (hF : 0 < frob a) {σ : ℝ}
    (hσ : ∀ e, σ * ‖e‖ ^ 2 ≤ residSq a e) (r : Fin m → ℝ) (z : E) (k : ℕ) (x : E) :
    expErr a (fun i => ⟪a i, z⟫ + r i) z k x ≤
      (1 - σ / frob a) ^ k * ‖x - z‖ ^ 2 +
        (∑ j ∈ Finset.range k, (1 - σ / frob a) ^ j) * ((∑ i, r i ^ 2) / frob a) := by
  set ρ := 1 - σ / frob a with hρ
  have hρ0 : 0 ≤ ρ := by
    rw [hρ, sub_nonneg, div_le_one hF]; exact le_frob_of_lowerFrame hF hσ
  induction k generalizing x with
  | zero => simp [expErr]
  | succ k ih =>
    set R := (∑ i, r i ^ 2) / frob a
    set C := (∑ j ∈ Finset.range k, ρ ^ j) * R
    calc expErr a (fun i => ⟪a i, z⟫ + r i) z (k + 1) x
        ≤ ∑ i, prob a i * (ρ ^ k * ‖kaczStep (a i) (⟪a i, z⟫ + r i) x - z‖ ^ 2 + C) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (prob_nonneg a i)
      _ = ρ ^ k * ∑ i, prob a i * ‖kaczStep (a i) (⟪a i, z⟫ + r i) x - z‖ ^ 2 + C := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prob hF, one_mul,
            Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ρ ^ k * (‖x - z‖ ^ 2 - residSq a (x - z) / frob a + R) + C := by
          gcongr; exact expected_step_le hF r x z
      _ ≤ ρ ^ k * (ρ * ‖x - z‖ ^ 2 + R) + C := by
          gcongr
          rw [hρ, sub_mul, one_mul, div_mul_eq_mul_div, sub_le_sub_iff_left]
          exact div_le_div_of_nonneg_right (hσ _) hF.le
      _ = ρ ^ (k + 1) * ‖x - z‖ ^ 2 + (∑ j ∈ Finset.range (k + 1), ρ ^ j) * R := by
          rw [Finset.sum_range_succ]; ring

/-- **Strohmer–Vershynin (2009), Thm 2.** Consistent system:
`E ‖x_k - z‖² ≤ (1 - σ / ‖A‖_F²)^k ‖x₀ - z‖²`. -/
theorem strohmer_vershynin {a : Fin m → E} (hF : 0 < frob a) {σ : ℝ}
    (hσ : ∀ e, σ * ‖e‖ ^ 2 ≤ residSq a e) (z : E) (k : ℕ) (x : E) :
    expErr a (fun i => ⟪a i, z⟫) z k x ≤ (1 - σ / frob a) ^ k * ‖x - z‖ ^ 2 := by
  simpa using expErr_le hF hσ 0 z k x

/-- Noise floor: `E ‖x_k - z‖² ≤ ρ^k ‖x₀ - z‖² + ‖r‖² / σ` (Needell 2010 type). -/
theorem expErr_le_noise_floor {a : Fin m → E} (hF : 0 < frob a) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ : ∀ e, σ * ‖e‖ ^ 2 ≤ residSq a e) (r : Fin m → ℝ) (z : E) (k : ℕ) (x : E) :
    expErr a (fun i => ⟪a i, z⟫ + r i) z k x ≤
      (1 - σ / frob a) ^ k * ‖x - z‖ ^ 2 + (∑ i, r i ^ 2) / σ := by
  refine (expErr_le hF hσ r z k x).trans ((add_le_add_iff_left _).2 ?_)
  have hρ0 : 0 ≤ 1 - σ / frob a := by
    rw [sub_nonneg, div_le_one hF]; exact le_frob_of_lowerFrame hF hσ
  have hρ1 : 1 - σ / frob a < 1 := by have := div_pos hσ0 hF; linarith
  have hgeo : ∑ j ∈ Finset.range k, (1 - σ / frob a) ^ j ≤ frob a / σ := by
    rw [geom_sum_eq hρ1.ne]
    have hd : (1 - σ / frob a) - 1 = -(σ / frob a) := by ring
    rw [hd, div_neg, ← neg_div, neg_sub, div_div_eq_mul_div, mul_div_assoc]
    exact mul_le_of_le_one_left (div_nonneg hF.le hσ0.le)
      (by have := pow_nonneg hρ0 k; linarith)
  have hR : 0 ≤ (∑ i, r i ^ 2) / frob a :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hF.le
  calc (∑ j ∈ Finset.range k, (1 - σ / frob a) ^ j) * ((∑ i, r i ^ 2) / frob a)
      ≤ frob a / σ * ((∑ i, r i ^ 2) / frob a) := mul_le_mul_of_nonneg_right hgeo hR
    _ = (∑ i, r i ^ 2) / σ := by
      have := hσ0.ne'; have := hF.ne'; field_simp

/-- Consistent systems with `σ > 0`: the expected squared error tends to zero. -/
theorem expErr_tendsto_zero {a : Fin m → E} (hF : 0 < frob a) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ : ∀ e, σ * ‖e‖ ^ 2 ≤ residSq a e) (z x : E) :
    Tendsto (fun k => expErr a (fun i => ⟪a i, z⟫) z k x) atTop (𝓝 0) := by
  have hρ0 : 0 ≤ 1 - σ / frob a := by
    rw [sub_nonneg, div_le_one hF]; exact le_frob_of_lowerFrame hF hσ
  have hρ1 : 1 - σ / frob a < 1 := by have := div_pos hσ0 hF; linarith
  have hlim : Tendsto (fun k => (1 - σ / frob a) ^ k * ‖x - z‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (‖x - z‖ ^ 2)
  refine squeeze_zero (fun k => ?_) (fun k => strohmer_vershynin hF hσ z k x) hlim
  rw [expErr_eq_sum_paths]
  exact Finset.sum_nonneg fun s _ =>
    mul_nonneg (Finset.prod_nonneg fun j _ => prob_nonneg a _) (sq_nonneg _)


/-! ### Full column rank gives a positive lower frame bound -/

/-- The forward map `e ↦ (⟪a i, e⟫)ᵢ` into `ℓ²(Fin m)`. -/
noncomputable def fwd (a : Fin m → E) : E →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun e := WithLp.toLp 2 fun i => ⟪a i, e⟫
  map_add' x y := by
    rw [← WithLp.toLp_add]; congr 1; funext i; simp [inner_add_right]
  map_smul' c x := by
    rw [RingHom.id_apply, ← WithLp.toLp_smul]; congr 1; funext i; simp [real_inner_smul_right]

theorem norm_fwd_sq (a : Fin m → E) (e : E) : ‖fwd a e‖ ^ 2 = residSq a e := by
  rw [EuclideanSpace.real_norm_sq_eq, residSq]; rfl

/-- In finite dimension, full column rank (`⟪a i, e⟫ = 0` for all `i` forces `e = 0`) gives a
lower frame bound `σ ‖e‖² ≤ ‖Ae‖²` with `σ > 0`, i.e. `σ_min(A)² > 0`. -/
theorem exists_lowerFrame [FiniteDimensional ℝ E] {a : Fin m → E}
    (hrank : ∀ e, (∀ i, ⟪a i, e⟫ = 0) → e = 0) :
    ∃ σ > 0, ∀ e, σ * ‖e‖ ^ 2 ≤ residSq a e := by
  have hinj : Function.Injective (fwd a) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    refine hrank e fun i => ?_
    have := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i) he
    simpa [fwd] using this
  obtain ⟨K, hK, hA⟩ := (LinearMap.injective_iff_antilipschitz (fwd a)).1 hinj
  have hKpos : (0 : ℝ) < K := hK
  refine ⟨1 / (K : ℝ) ^ 2, by positivity, fun e => ?_⟩
  have hb := ZeroHomClass.bound_of_antilipschitz (fwd a) hA e
  have h2 : ‖e‖ ^ 2 ≤ (K : ℝ) ^ 2 * residSq a e := by
    rw [← norm_fwd_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

/-! ### Sharpness: orthonormal rows -/

/-- For the standard basis rows of `ℝⁿ` the Strohmer–Vershynin bound is an equality:
`E ‖x_k - z‖² = (1 - 1/n)^k ‖x₀ - z‖²`. -/
theorem stdBasis_expErr_eq {n : ℕ} (hn : 0 < n) (z : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    expErr (fun i => EuclideanSpace.single i 1) (fun i => ⟪EuclideanSpace.single i 1, z⟫) z k x =
      (1 - 1 / (n : ℝ)) ^ k * ‖x - z‖ ^ 2 := by
  set a : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i 1
  have hfrob : frob a = n := by simp [frob, a]
  have hres : ∀ e, residSq a e = ‖e‖ ^ 2 := by
    intro e; simp [residSq, a, EuclideanSpace.inner_single_left, EuclideanSpace.real_norm_sq_eq]
  have hF : 0 < frob a := by rw [hfrob]; exact_mod_cast hn
  have ha : ∀ i, a i ≠ 0 := fun i h => by
    simpa [a] using congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) h
  induction k generalizing x with
  | zero => simp [expErr]
  | succ k ih =>
    rw [expErr]
    simp_rw [ih]
    have := expected_step_eq hF ha 0 x z
    simp only [Pi.zero_apply, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, zero_div] at this
    rw [show (∑ i, prob a i * ((1 - 1 / (n : ℝ)) ^ k *
        ‖kaczStep (a i) ⟪a i, z⟫ x - z‖ ^ 2)) =
        (1 - 1 / (n : ℝ)) ^ k * ∑ i, prob a i * ‖kaczStep (a i) ⟪a i, z⟫ x - z‖ ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
    rw [this, hres, hfrob]; ring

/-! ### Deterministic sketching -/

namespace Sketch

variable {d : ℕ}

/-- Sketched rows `c j = ∑ i, S j i • a i` (the rows of `S A`). -/
noncomputable def sketchRows (S : Matrix (Fin d) (Fin m) ℝ) (a : Fin m → E) : Fin d → E :=
  fun j => ∑ i, S j i • a i

/-- Sketched data `S b`. -/
def sketchData (S : Matrix (Fin d) (Fin m) ℝ) (b : Fin m → ℝ) : Fin d → ℝ :=
  fun j => ∑ i, S j i * b i

theorem inner_sketchRows (S : Matrix (Fin d) (Fin m) ℝ) (a : Fin m → E) (j : Fin d) (e : E) :
    ⟪sketchRows S a j, e⟫ = ∑ i, S j i * ⟪a i, e⟫ := by
  simp [sketchRows, sum_inner, real_inner_smul_left]

/-- Sketching keeps the solution: `S (A z + r) = (S A) z + S r`. -/
theorem sketchData_eq (S : Matrix (Fin d) (Fin m) ℝ) (a : Fin m → E) (z : E) (r : Fin m → ℝ) :
    sketchData S (fun i => ⟪a i, z⟫ + r i) =
      fun j => ⟪sketchRows S a j, z⟫ + sketchData S r j := by
  funext j; simp [sketchData, inner_sketchRows, mul_add, Finset.sum_add_distrib]

/-- `S` is an `ε`-embedding of the range of `A`: `(1-ε)² ‖Ae‖² ≤ ‖SAe‖² ≤ (1+ε)² ‖Ae‖²`.
This is the property a Johnson–Lindenstrauss sketch has with high probability; here it is a
hypothesis. -/
def IsSubspaceEmbedding (S : Matrix (Fin d) (Fin m) ℝ) (a : Fin m → E) (ε : ℝ) : Prop :=
  ∀ e, (1 - ε) ^ 2 * residSq a e ≤ residSq (sketchRows S a) e ∧
    residSq (sketchRows S a) e ≤ (1 + ε) ^ 2 * residSq a e

/-- The sketched system inherits the lower frame bound, scaled by `(1-ε)²`. -/
theorem sketch_lowerFrame {S : Matrix (Fin d) (Fin m) ℝ} {a : Fin m → E} {ε σ : ℝ}
    (hS : IsSubspaceEmbedding S a ε) (hσ : ∀ e, σ * ‖e‖ ^ 2 ≤ residSq a e) (e : E) :
    (1 - ε) ^ 2 * σ * ‖e‖ ^ 2 ≤ residSq (sketchRows S a) e := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hσ e) (sq_nonneg _)).trans (hS e).1

/-- Parseval: `‖A‖_F² = ∑ₖ ‖A bₖ‖²` over any orthonormal basis. -/
theorem frob_eq_sum_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (a : Fin m → E) :
    frob a = ∑ k, residSq a (b k) := by
  simp only [frob, residSq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← b.sum_sq_norm_inner_right (a i)]
  exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs, real_inner_comm]

theorem frob_sketch_le [FiniteDimensional ℝ E] {S : Matrix (Fin d) (Fin m) ℝ} {a : Fin m → E}
    {ε : ℝ} (hS : IsSubspaceEmbedding S a ε) : frob (sketchRows S a) ≤ (1 + ε) ^ 2 * frob a := by
  rw [frob_eq_sum_basis (stdOrthonormalBasis ℝ E), frob_eq_sum_basis (stdOrthonormalBasis ℝ E),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (hS _).2

theorem frob_sketch_ge [FiniteDimensional ℝ E] {S : Matrix (Fin d) (Fin m) ℝ} {a : Fin m → E}
    {ε : ℝ} (hS : IsSubspaceEmbedding S a ε) : (1 - ε) ^ 2 * frob a ≤ frob (sketchRows S a) := by
  rw [frob_eq_sum_basis (stdOrthonormalBasis ℝ E), frob_eq_sum_basis (stdOrthonormalBasis ℝ E),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (hS _).1

/-- **Sketched randomized Kaczmarz.** If `S` is an `ε`-embedding of the range of `A` (`ε < 1`),
randomized Kaczmarz on the sketched consistent system `(S A) x = S b` contracts at rate
`1 - ((1-ε)/(1+ε))² σ / ‖A‖_F²`, measured in the original solution. -/
theorem sketched_strohmer_vershynin [FiniteDimensional ℝ E] {S : Matrix (Fin d) (Fin m) ℝ}
    {a : Fin m → E} (hF : 0 < frob a) {σ ε : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : ∀ e, σ * ‖e‖ ^ 2 ≤ residSq a e) (hε1 : ε < 1)
    (hS : IsSubspaceEmbedding S a ε) (z : E) (k : ℕ) (x : E) :
    expErr (sketchRows S a) (sketchData S fun i => ⟪a i, z⟫) z k x ≤
      (1 - ((1 - ε) / (1 + ε)) ^ 2 * σ / frob a) ^ k * ‖x - z‖ ^ 2 := by
  have h1 : 0 < (1 - ε) ^ 2 := by have : 0 < 1 - ε := by linarith
                                  positivity
  have hFc : 0 < frob (sketchRows S a) := lt_of_lt_of_le (mul_pos h1 hF) (frob_sketch_ge hS)
  have hdata : (sketchData S fun i => ⟪a i, z⟫) = fun j => ⟪sketchRows S a j, z⟫ := by
    simpa [sketchData] using sketchData_eq S a z 0
  rw [hdata]
  refine (strohmer_vershynin hFc (sketch_lowerFrame hS hσ) z k x).trans ?_
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ k) (sq_nonneg _)
  · rw [sub_nonneg, div_le_one hFc]
    exact le_frob_of_lowerFrame hFc (sketch_lowerFrame hS hσ)
  · apply sub_le_sub_left
    rw [div_pow, div_mul_eq_mul_div, div_div]
    exact div_le_div_of_nonneg_left (by positivity) hFc (frob_sketch_le hS)

/-- Sum of squared residuals `∑ i, (⟪a i, x⟫ - b i)²`. -/
noncomputable def lsResid (a : Fin m → E) (b : Fin m → ℝ) (x : E) : ℝ :=
  ∑ i, (⟪a i, x⟫ - b i) ^ 2

/-- **Sketch-and-solve.** If `S` embeds every residual vector `A x - b` with distortion `ε`,
any minimiser `x̂` of the sketched residual is `(1+ε)²/(1-ε)²`-optimal in squared residual. -/
theorem sketch_solve_residual_le {S : Matrix (Fin d) (Fin m) ℝ} {a : Fin m → E}
    {b : Fin m → ℝ} {ε : ℝ}
    (hS : ∀ x, (1 - ε) ^ 2 * lsResid a b x ≤ lsResid (sketchRows S a) (sketchData S b) x ∧
      lsResid (sketchRows S a) (sketchData S b) x ≤ (1 + ε) ^ 2 * lsResid a b x)
    {xh : E} (hmin : ∀ x, lsResid (sketchRows S a) (sketchData S b) xh ≤
      lsResid (sketchRows S a) (sketchData S b) x) (x : E) :
    (1 - ε) ^ 2 * lsResid a b xh ≤ (1 + ε) ^ 2 * lsResid a b x :=
  (hS xh).1.trans ((hmin x).trans (hS x).2)

theorem lsResid_consistent (a : Fin m → E) (z x : E) :
    lsResid a (fun i => ⟪a i, z⟫) x = residSq a (x - z) := by
  simp [lsResid, residSq, inner_sub_right]

/-- **Exact recovery from a sketch.** For a consistent system and an `ε`-embedding with `ε < 1`,
every solution of the sketched system `(S A) x = S b` solves `A x = b`. -/
theorem sketch_exact_recovery {S : Matrix (Fin d) (Fin m) ℝ} {a : Fin m → E} {ε : ℝ}
    (hε1 : ε < 1) (hS : IsSubspaceEmbedding S a ε) {z x : E}
    (hx : ∀ j, ⟪sketchRows S a j, x⟫ = sketchData S (fun i => ⟪a i, z⟫) j) (i : Fin m) :
    ⟪a i, x⟫ = ⟪a i, z⟫ := by
  have hdata : (sketchData S fun i => ⟪a i, z⟫) = fun j => ⟪sketchRows S a j, z⟫ := by
    simpa [sketchData] using sketchData_eq S a z 0
  have h0 : residSq (sketchRows S a) (x - z) = 0 := by
    simp [residSq, inner_sub_right, hx, hdata]
  have h1 : 0 < (1 - ε) ^ 2 := by have : 0 < 1 - ε := by linarith
                                  positivity
  have hle : residSq a (x - z) ≤ 0 := by
    have := (hS (x - z)).1; rw [h0] at this
    nlinarith
  have hzero : residSq a (x - z) = 0 := le_antisymm hle (residSq_nonneg a _)
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (⟪a i, x - z⟫)).1 hzero i
    (Finset.mem_univ i)
  rw [inner_sub_right] at this
  linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 this]

/-- In finite dimension a minimiser of any least-squares residual exists (e.g. of the sketched
problem), by orthogonal projection onto the range of the forward map. -/
theorem exists_lsResid_minimizer [FiniteDimensional ℝ E] (c : Fin d → E) (β : Fin d → ℝ) :
    ∃ xh, ∀ x, lsResid c β xh ≤ lsResid c β x := by
  set K := LinearMap.range (fwd c)
  set u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 β
  have hres : ∀ x, lsResid c β x = ‖u - fwd c x‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq, lsResid]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [u, fwd]; ring
  obtain ⟨v, hvK, hv⟩ := K.exists_norm_eq_iInf_of_complete_subspace
    (Submodule.isComplete_of_finiteDimensional K) u
  obtain ⟨xh, rfl⟩ := LinearMap.mem_range.1 hvK
  refine ⟨xh, fun x => ?_⟩
  rw [hres, hres]
  gcongr
  rw [hv]
  exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    (⟨fwd c x, LinearMap.mem_range_self _ _⟩ : K)


end Sketch

/-! ### Random sign sketches are isometric in expectation -/

namespace Rademacher

/-- Rademacher sign `±1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

/-- For `i ≠ j`, the signs `ε i`, `ε j` are uncorrelated over all `2^m` sign patterns. -/
theorem sum_sgn_mul_sgn {i j : Fin m} (hij : i ≠ j) :
    ∑ ε : Fin m → Bool, sgn (ε i) * sgn (ε j) = 0 := by
  set f : (Fin m → Bool) → (Fin m → Bool) := fun ε => Function.update ε i (!ε i)
  have hf : Function.Involutive f := by
    intro ε; funext k; by_cases hk : k = i <;> simp [f, Function.update, hk]
  have h := Equiv.sum_comp (hf.toPerm f) fun ε : Fin m → Bool => sgn (ε i) * sgn (ε j)
  have hflip : ∀ ε : Fin m → Bool,
      sgn (f ε i) * sgn (f ε j) = -(sgn (ε i) * sgn (ε j)) := by
    intro ε
    have hj : f ε j = ε j := by simp [f, Ne.symm hij]
    rw [hj]; simp only [f, Function.update_self]
    generalize ε i = x; generalize ε j = y
    cases x <;> cases y <;> norm_num [sgn]
  simp only [Function.Involutive.coe_toPerm, hflip, Finset.sum_neg_distrib] at h
  linarith

/-- **A random sign sketch is an isometry in expectation**: averaging over all `2^m` sign
vectors, `E (∑ i, εᵢ vᵢ)² = ∑ i, vᵢ²`. (Johnson–Lindenstrauss concentration is not proved.) -/
theorem rademacher_sketch_mean (v : Fin m → ℝ) :
    (∑ ε : Fin m → Bool, (∑ i, sgn (ε i) * v i) ^ 2) / 2 ^ m = ∑ i, v i ^ 2 := by
  have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [div_eq_iff hpow]
  have hexp : ∀ ε : Fin m → Bool, (∑ i, sgn (ε i) * v i) ^ 2 =
      ∑ i, ∑ j, v i * v j * (sgn (ε i) * sgn (ε j)) := by
    intro ε; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m → Bool))), ← Finset.mul_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [← sq, sgn_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
  · intro j _ hj; rw [sum_sgn_mul_sgn (Ne.symm hj), mul_zero]
  · simp

end Rademacher

end MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND
