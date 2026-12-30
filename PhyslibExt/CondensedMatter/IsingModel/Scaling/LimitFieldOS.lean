/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SpreadDichotomy
public import Mathlib.Analysis.Complex.Order

/-!
# Osterwalder–Schrader Type Properties of the Limit Field of the Critical 3D Ising Model

`limitField_properties` collects what is proved about **every** limit field `μ` of the critical
3D Ising model, along **every** sequence of scales `φ → ∞` along which the finite-dimensional laws
converge (`exists_isFieldLimit`: inside every sequence of scales there is one). The field `X` is a
random function on the continuous compactly supported tests `ℝ³ → ℝ`; see `OSProperties`:

* `linear`: `X (a f + g) = a X f + X g` almost surely;
* `expMoment`: exponential moments, `𝔼 cosh(X f) ≤ 2 exp(16 (8A+2)³ (2A+1)³ M²)` for `|f| ≤ M`
  supported in `[-A, A]³`;
* `euclid`: the law is invariant under every motion `z ↦ O z + b`, `O` orthogonal (reflections
  included), `b` real;
* `reflectionPositive`: **reflection positivity in every plane** `{u · z = c}`, for every bounded
  continuous complex function of finitely many `X fᵢ` with `fᵢ` supported in `{u · z ≥ c}`;
* `even`: `-X` and `X` have the same law;
* `nonzero`: `𝔼 (X f)² ≥ 8` for `f ≥ 0` with `f = 1` on `[-2, 2]³`, so the field is not zero.

## What is not covered

* **Clustering** (ergodicity under translations, uniqueness of the vacuum) is not proved. The
  properties above do not exclude a field with a random constant part.
* They do not exclude white noise either: `nonzero` uses a test overlapping itself. The limit field
  has correlations at positive distance iff the critical two-point function summed over boxes grows
  across a fixed window at infinitely many of the scales `φ`; see `SpreadDichotomy`.
* `expMoment` depends on a box containing the support. No bound by an `L^p` or Schwartz norm of the
  test over all of `ℝ³` is proved, nor the extension of `X` to Schwartz functions as a tempered
  distribution.
* The limit may depend on the scales `φ`: convergence along all scales is not proved, and neither is
  scale or conformal invariance.

Reflection positivity in the coordinate plane is the lattice property `freeState_refl_nonneg`; the
other planes come from it by the Euclidean invariance of the limit. Rotation invariance is the
theorem of Z. Qiu (arXiv:2612.26587); see `ContactRotInv` for this and further credits.

`exists_correlated_limitField`: there is a limit field with all these properties **and** with
positive covariance between two nonnegative tests whose supports are at positive distance.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction CompactlySupported Matrix ComplexOrder ComplexConjugate
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.Contact
open StatMech.Ising.Scaling.AngularInduction

variable {d : ℕ}

/-! ## Reflections -/

/-- The reflection matrix `1 - (2 / v·v) v vᵀ` (the identity for `v = 0`). -/
noncomputable def house (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (2 / (v ⬝ᵥ v)) • Matrix.vecMulVec v v

lemma house_mulVec (v z : Fin d → ℝ) :
    house v *ᵥ z = z - (2 / (v ⬝ᵥ v) * (v ⬝ᵥ z)) • v := by
  rw [house, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  ring

lemma house_transpose (v : Fin d → ℝ) : (house v)ᵀ = house v := by
  rw [house, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec]

lemma house_house_mulVec (v z : Fin d → ℝ) : house v *ᵥ (house v *ᵥ z) = z := by
  rcases eq_or_ne (v ⬝ᵥ v) 0 with h | h
  · simp [house_mulVec, h]
  · rw [house_mulVec v (house v *ᵥ z), house_mulVec]
    ext i
    simp only [dotProduct_sub, dotProduct_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

lemma isOrth_house (v : Fin d → ℝ) : IsOrth (house v) := by
  unfold IsOrth
  rw [house_transpose]
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← Matrix.mulVec_mulVec, house_house_mulVec, Matrix.one_mulVec]

/-- For unit vectors `u`, `e` the reflection along `e - u` exchanges them. -/
lemma house_sub_mulVec {u e : Fin d → ℝ} (hu : u ⬝ᵥ u = 1) (he : e ⬝ᵥ e = 1) :
    house (e - u) *ᵥ u = e := by
  have h1 : (e - u) ⬝ᵥ (e - u) = 2 - 2 * (e ⬝ᵥ u) := by
    simp only [dotProduct_sub, sub_dotProduct, hu, he, dotProduct_comm u e]; ring
  have h2 : (e - u) ⬝ᵥ u = e ⬝ᵥ u - 1 := by rw [sub_dotProduct, hu]
  rw [house_mulVec, h1, h2]
  rcases eq_or_ne (e ⬝ᵥ u) 1 with h | h
  · have h0 : e - u = 0 := dotProduct_self_eq_zero.mp (by rw [h1, h]; ring)
    rw [h0, smul_zero, sub_zero]; exact (sub_eq_zero.mp h0).symm
  · have h3 : 2 / (2 - 2 * (e ⬝ᵥ u)) * (e ⬝ᵥ u - 1) = -1 := by
      have : 2 - 2 * (e ⬝ᵥ u) ≠ 0 := fun h0 => h (by linarith)
      field_simp; ring
    rw [h3]; ext i; simp

/-- The reflection of a test in the plane `{u · z = c}`: `z ↦ f(z - 2 (u·z - c) u)`, for a unit
vector `u`. -/
noncomputable def reflect (u : Fin d → ℝ) (c : ℝ) (f : Test d) : Test d :=
  euclid (isOrth_house u) ((2 * c) • u) f

lemma reflect_apply {u : Fin d → ℝ} (hu : u ⬝ᵥ u = 1) (c : ℝ) (f : Test d) (z : Fin d → ℝ) :
    reflect u c f z = f (z - (2 * (u ⬝ᵥ z - c)) • u) := by
  rw [reflect, euclid_apply, house_transpose, house_mulVec, hu]
  congr 1
  ext i
  simp only [dotProduct_sub, dotProduct_smul, hu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma reflect_reflect {u : Fin d → ℝ} (hu : u ⬝ᵥ u = 1) (c : ℝ) (f : Test d) :
    reflect u c (reflect u c f) = f := by
  ext z
  rw [reflect_apply hu, reflect_apply hu]
  congr 1
  ext i
  simp only [dotProduct_sub, dotProduct_smul, hu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## Reflection positivity in a coordinate plane -/

/-- Reflection positivity of the lattice field, for real functions of finitely many tests supported
in `{z_i ≥ 0}`. -/
lemma lattice_rp (i₀ : Fin d) {n k : ℕ} (hn : 1 ≤ n) {f g : Fin k → Test d}
    (hf : ∀ i z, f i z ≠ 0 → 0 ≤ z i₀) (hg : ∀ i z, g i z = f i ((coordReal i₀).τ z))
    (G : (Fin k → ℝ) →ᵇ ℝ) :
    0 ≤ ∫ ω, G (fun i => smeared n (g i) ω) * G (fun i => smeared n (f i) ω) ∂(critFree d) := by
  have hc : Continuous fun ω : ConfigSpace (Site d) => G fun i => smeared n (f i) ω :=
    G.continuous.comp (continuous_pi fun i => continuous_smeared hn (f i))
  have hh : (coordRefl i₀).DependsOnHalf fun ω => G fun i => smeared n (f i) ω :=
    fun ω ω' hω => by
      beta_reduce
      congr 1
      funext i
      rw [smeared_eq' hn, smeared_eq' hn]
      exact latticeField_dependsOnHalf (coordReal i₀) (tbox (f i)) hn (hf i) ω ω' hω
  have h := (coordRefl i₀).freeState_refl_nonneg (Ising.betaC d) 0
    (BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩) hh
  refine h.trans_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_))
  change G (fun i => smeared n (f i) ((coordRefl i₀).act ω)) * _ = _
  refine congrArg (· * _) (congrArg G (funext fun i => ?_))
  have hs : SupportedIn (tbox (f i) : ℝ) (g i) := fun z hz j => by
    have h1 := supportedIn_tbox (f i) _ (by rwa [hg] at hz) j
    simp only [coordReal] at h1
    split_ifs at h1 <;> simpa using h1
  rw [smeared_eq' hn, latticeField_act (coordReal i₀), smeared_eq hn hs]
  exact congrArg (latticeField d (tbox (f i)) n · ω) (funext fun z => (hg i z).symm)

lemma IsFieldLimit.rp_coord {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test d → ℝ)}
    (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop) (i₀ : Fin d) {k : ℕ} {f g : Fin k → Test d}
    (hf : ∀ i z, f i z ≠ 0 → 0 ≤ z i₀) (hg : ∀ i z, g i z = f i ((coordReal i₀).τ z))
    (G : (Fin k → ℝ) →ᵇ ℝ) :
    0 ≤ ∫ X, G (fun i => X (g i)) * G (fun i => X (f i)) ∂(μ : Measure (Test d → ℝ)) := by
  let H : (Fin (k + k) → ℝ) →ᵇ ℝ :=
    G.compContinuous ⟨fun v i => v (Fin.castAdd k i), by fun_prop⟩ *
      G.compContinuous ⟨fun v i => v (Fin.natAdd k i), by fun_prop⟩
  have e : ∀ Y : Test d → ℝ, H (fun i => Y (Fin.append g f i)) =
      G (fun i => Y (g i)) * G (fun i => Y (f i)) := fun Y => by
    change G (fun i => Y (Fin.append g f (Fin.castAdd k i))) *
      G (fun i => Y (Fin.append g f (Fin.natAdd k i))) = _
    simp only [Fin.append_left, Fin.append_right]
  have t := h (k + k) (Fin.append g f) H
  simp only [e] at t
  refine ge_of_tendsto (t.congr fun n => integral_congr_ae (Eventually.of_forall fun ω =>
    e fun q => smeared (φ n) q ω)) ?_
  filter_upwards [hφ.eventually_ge_atTop 1] with n hn
  exact lattice_rp i₀ hn hf hg G

/-! ## Reflection positivity in every plane -/

section Three

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)}

/-- Expectations are invariant under Euclidean motions. -/
lemma IsFieldLimit.integral_euclid (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : IsOrth O) (b : Fin 3 → ℝ) {k : ℕ} (f : Fin k → Test 3)
    {G : (Fin k → ℝ) → ℝ} (hG : Continuous G) :
    ∫ X, G (fun i => X (euclid hO b (f i))) ∂(μ : Measure (Test 3 → ℝ)) =
      ∫ X, G (fun i => X (f i)) ∂(μ : Measure (Test 3 → ℝ)) := by
  conv_rhs => rw [← h.map_euclid hφ hO b]
  rw [integral_map (measurable_euclid hO b).aemeasurable (aestronglyMeasurable_coords _ f hG)]

/-- The two-block form of `integral_euclid`. -/
lemma IsFieldLimit.integral_euclid₂ (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : IsOrth O) (b : Fin 3 → ℝ) {k : ℕ} (f g : Fin k → Test 3)
    (G H : (Fin k → ℝ) →ᵇ ℝ) :
    ∫ X, G (fun i => X (euclid hO b (g i))) * H (fun i => X (euclid hO b (f i)))
        ∂(μ : Measure (Test 3 → ℝ)) =
      ∫ X, G (fun i => X (g i)) * H (fun i => X (f i)) ∂(μ : Measure (Test 3 → ℝ)) := by
  have := h.integral_euclid hφ hO b (Fin.append g f)
    (G := fun v => G (fun i => v (Fin.castAdd k i)) * H (fun i => v (Fin.natAdd k i)))
    (by fun_prop)
  simpa only [Fin.append_left, Fin.append_right] using this

/-- **Reflection positivity of the limit field in every plane**, real functions. -/
theorem IsFieldLimit.rp_real (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (c : ℝ) {k : ℕ} {f : Fin k → Test 3}
    (hf : ∀ i z, f i z ≠ 0 → c ≤ u ⬝ᵥ z) (G : (Fin k → ℝ) →ᵇ ℝ) :
    0 ≤ ∫ X, G (fun i => X (reflect u c (f i))) * G (fun i => X (f i))
      ∂(μ : Measure (Test 3 → ℝ)) := by
  -- the motion `z ↦ O z - c e₀` carries `{u · z = c}` to `{z₀ = 0}`
  set e : Fin 3 → ℝ := Pi.single 0 1 with he
  have hee : e ⬝ᵥ e = 1 := by simp [he]
  set v := e - u
  have hv : house v *ᵥ u = e := house_sub_mulVec hu hee
  have hv' : house v *ᵥ e = u := by rw [← hv, house_house_mulVec]
  have hdot : ∀ z, u ⬝ᵥ (house v *ᵥ z) = z 0 := fun z => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, house_transpose, hv]
    simp [he]
  have key := h.integral_euclid₂ hφ (isOrth_house v) (-(c • e)) f
    (fun i => reflect u c (f i)) G G
  rw [← key]
  have hE : ∀ (q : Test 3) z, euclid (isOrth_house v) (-(c • e)) q z =
      q (house v *ᵥ z + c • u) := fun q z => by
    rw [euclid_apply, house_transpose, sub_neg_eq_add, Matrix.mulVec_add, Matrix.mulVec_smul, hv']
  refine h.rp_coord hφ 0 (fun i z hz => ?_) (fun i z => ?_) G
  · rw [hE] at hz
    have := hf i _ hz
    rw [dotProduct_add, hdot, dotProduct_smul, hu, smul_eq_mul, mul_one] at this
    linarith
  · rw [hE, hE, reflect_apply hu]
    congr 1
    have hτ : (coordReal (0 : Fin 3)).τ z = z - (2 * z 0) • e := by
      ext j
      by_cases hj : j = 0
      · subst hj; simp [coordReal, he]; ring
      · simp [coordReal, he, hj]
    rw [hτ, Matrix.mulVec_sub, Matrix.mulVec_smul, hv', dotProduct_add, hdot, dotProduct_smul, hu]
    ext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Reflection positivity of the limit field in every plane** `{u · z = c}`: for bounded
continuous complex `F` and tests supported in `{u · z ≥ c}`,
`𝔼[conj F(X θf₁, …, X θf_k) F(X f₁, …, X f_k)] ≥ 0`, where `θ` reflects the tests. -/
theorem IsFieldLimit.rp (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (c : ℝ) {k : ℕ} {f : Fin k → Test 3}
    (hf : ∀ i z, f i z ≠ 0 → c ≤ u ⬝ᵥ z) (F : (Fin k → ℝ) →ᵇ ℂ) :
    0 ≤ ∫ X, conj (F fun i => X (reflect u c (f i))) * F (fun i => X (f i))
      ∂(μ : Measure (Test 3 → ℝ)) := by
  let G : (Fin k → ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun v => (F v).re) (Complex.continuous_re.comp F.continuous) ‖F‖
    fun v => (Complex.abs_re_le_norm _).trans (F.norm_coe_le_norm v)
  let H : (Fin k → ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun v => (F v).im) (Complex.continuous_im.comp F.continuous) ‖F‖
    fun v => (Complex.abs_im_le_norm _).trans (F.norm_coe_le_norm v)
  have hint : ∀ (P Q : (Fin k → ℝ) →ᵇ ℝ), Integrable (fun X : Test 3 → ℝ =>
      P (fun i => X (reflect u c (f i))) * Q (fun i => X (f i)))
      (μ : Measure (Test 3 → ℝ)) := fun P Q =>
    Integrable.of_bound ((aestronglyMeasurable_coords _ _ P.continuous).mul
      (aestronglyMeasurable_coords _ _ Q.continuous)) (‖P‖ * ‖Q‖)
      (Eventually.of_forall fun X => (norm_mul_le _ _).trans (mul_le_mul (P.norm_coe_le_norm _)
        (Q.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)))
  -- the reflection exchanges the two blocks
  have hswap : ∫ X, G (fun i => X (reflect u c (f i))) * H (fun i => X (f i))
      ∂(μ : Measure (Test 3 → ℝ)) =
      ∫ X, H (fun i => X (reflect u c (f i))) * G (fun i => X (f i))
        ∂(μ : Measure (Test 3 → ℝ)) := by
    have := h.integral_euclid₂ hφ (isOrth_house u) ((2 * c) • u)
      (fun i => reflect u c (f i)) f H G
    change ∫ X : Test 3 → ℝ, H (fun i => X (reflect u c (f i))) *
      G (fun i => X (reflect u c (reflect u c (f i)))) ∂_ = _ at this
    simp only [reflect_reflect hu] at this
    rw [this]
    exact integral_congr_ae (Eventually.of_forall fun X => mul_comm _ _)
  have e : ∀ X : Test 3 → ℝ, conj (F fun i => X (reflect u c (f i))) * F (fun i => X (f i)) =
      ((G (fun i => X (reflect u c (f i))) * G (fun i => X (f i)) +
        H (fun i => X (reflect u c (f i))) * H (fun i => X (f i)) : ℝ) : ℂ) +
      ((G (fun i => X (reflect u c (f i))) * H (fun i => X (f i)) -
        H (fun i => X (reflect u c (f i))) * G (fun i => X (f i)) : ℝ) : ℂ) * Complex.I :=
    fun X => by
      apply Complex.ext
      · simp [G, H]
      · simp [G, H]; ring
  simp only [e]
  rw [integral_add ((hint G G).add (hint H H)).ofReal
    (((hint G H).sub (hint H G)).ofReal.mul_const _), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_add (hint G G) (hint H H),
    integral_sub (hint G H) (hint H G), hswap, sub_self, Complex.ofReal_zero, zero_mul, add_zero]
  exact Complex.zero_le_real.mpr (add_nonneg (h.rp_real hφ hu c hf G) (h.rp_real hφ hu c hf H))

/-! ## The limit field is not zero -/

/-- **The limit field is not zero**: `𝔼 (X f)² ≥ 8` for `f ≥ 0` with `f = 1` on `[-2, 2]³`, along
every sequence of scales. -/
theorem IsFieldLimit.second_moment_ge (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    {f : Test 3} (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, (∀ i, |y i| ≤ 2) → f y = 1) :
    8 ≤ ∫ X, X f ^ 2 ∂(μ : Measure (Test 3 → ℝ)) := by
  have t := h.tendsto_moment two_lt_three hφ (k := 2) fun _ => f
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at t
  refine ge_of_tendsto t ?_
  have hs : SupportedIn ((tbox f + 2 : ℕ) : ℝ) f :=
    (supportedIn_tbox f).mono (by push_cast; linarith)
  filter_upwards [hφ.eventually_ge_atTop 1] with n hn
  simp only [smeared_eq hn hs]
  exact le_trans (by norm_num) (latticeField_sq_ge two_lt_three (by omega) hn h0 h1)

/-! ## The collected theorem -/

/-- The properties proved for every limit field of the critical 3D Ising model. Clustering, a bound
by a norm on all of `ℝ³`, uniqueness of the limit, and scale or conformal invariance are **not** in
this list. -/
structure OSProperties (μ : Measure (Test 3 → ℝ)) : Prop where
  /-- The field is linear in the test. -/
  linear : ∀ (a : ℝ) (f g : Test 3), ∀ᵐ X ∂μ, X (a • f + g) = a * X f + X g
  /-- Exponential moments. -/
  expMoment : ∀ (A : ℕ) (M : ℝ) (f : Test 3), SupportedIn (A : ℝ) f → (∀ y, |f y| ≤ M) →
    Integrable (fun X => Real.cosh (X f)) μ ∧
      ∫ X, Real.cosh (X f) ∂μ ≤ 2 * Real.exp (expConst 3 A M)
  /-- Invariance in law under the full Euclidean group. -/
  euclid : ∀ (O : Matrix (Fin 3) (Fin 3) ℝ) (hO : IsOrth O) (b : Fin 3 → ℝ),
    μ.map (fun X f => X (Field.euclid hO b f)) = μ
  /-- Reflection positivity in every plane `{u · z = c}`. -/
  reflectionPositive : ∀ (u : Fin 3 → ℝ), u ⬝ᵥ u = 1 → ∀ (c : ℝ) (k : ℕ) (f : Fin k → Test 3),
    (∀ i z, f i z ≠ 0 → c ≤ u ⬝ᵥ z) → ∀ F : (Fin k → ℝ) →ᵇ ℂ,
      0 ≤ ∫ X, conj (F fun i => X (reflect u c (f i))) * F (fun i => X (f i)) ∂μ
  /-- Spin-flip symmetry. -/
  even : μ.map (fun X f => -X f) = μ
  /-- The field is not zero. -/
  nonzero : ∀ f : Test 3, (∀ y, 0 ≤ f y) → (∀ y, (∀ i, |y i| ≤ 2) → f y = 1) →
    8 ≤ ∫ X, X f ^ 2 ∂μ

/-- **Osterwalder–Schrader type properties of the critical 3D Ising field.** Every limit field,
along every sequence of scales `φ → ∞`, is almost surely linear, has exponential moments, is
invariant in law under rotations, reflections and real translations, is reflection positive in every
plane, is even, and is not zero. -/
theorem limitField_properties (hφ : Tendsto φ atTop atTop) (h : IsFieldLimit φ μ) :
    OSProperties (μ : Measure (Test 3 → ℝ)) where
  linear := h.ae_linear hφ
  expMoment _ _ f hs hM := ⟨h.integrable_cosh two_lt_three hφ f,
    h.integral_cosh_le two_lt_three hφ hs hM⟩
  euclid _ hO b := h.map_euclid hφ hO b
  reflectionPositive _ hu c _ _ hf F := h.rp hφ hu c hf F
  even := h.map_neg two_lt_three hφ
  nonzero _ h0 h1 := h.second_moment_ge hφ h0 h1

/-- Inside every sequence of scales there are scales with a limit field, and it has the properties
of `OSProperties`. -/
theorem exists_limitField_properties {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    ∃ (θ : ℕ → ℕ) (μ : ProbabilityMeasure (Test 3 → ℝ)), Tendsto θ atTop atTop ∧
      IsFieldLimit (fun n => ψ (θ n)) μ ∧ OSProperties (μ : Measure (Test 3 → ℝ)) := by
  obtain ⟨θ, μ, hθ, hμ⟩ := exists_isFieldLimit two_lt_three hψ
  exact ⟨θ, μ, hθ, hμ, limitField_properties (hψ.comp hθ) hμ⟩

/-- **A limit field with correlations at positive distance**: along suitable scales the limit field
has the properties of `OSProperties`, and two nonnegative tests with supports at positive distance
have positive covariance. -/
theorem exists_correlated_limitField :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (Test 3 → ℝ)), Tendsto φ atTop atTop ∧
      IsFieldLimit φ μ ∧ OSProperties (μ : Measure (Test 3 → ℝ)) ∧
      ∃ f g : Test 3, (∀ y, 0 ≤ f y) ∧ (∀ y, 0 ≤ g y) ∧
        (∃ δ > 0, ∀ y z, f y ≠ 0 → g z ≠ 0 → δ ≤ dist y z) ∧
        0 < ∫ X, X f * X g ∂(μ : Measure (Test 3 → ℝ)) := by
  choose ψ hψ hs using fun N => exists_spreadScale (d := 3) (by norm_num) N
  have hψ' : Tendsto ψ atTop atTop := tendsto_atTop_mono (fun N => (hψ N).le) tendsto_id
  obtain ⟨θ, μ, hθ, hμ, hos⟩ := exists_limitField_properties hψ'
  exact ⟨_, μ, hψ'.comp hθ, hμ, hos, hμ.exists_separated_pos two_lt_three (hψ'.comp hθ)
    (grows_of_spreadScale two_lt_three (Frequently.of_forall fun n => hs (θ n)))⟩

end Three

end StatMech.Ising.Scaling.Field
