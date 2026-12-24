/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldTemperedLaw

/-!
# Osterwalder–Schrader Properties of the Tempered Limit Field

`limitField_tempered`: every limit field of the critical 3D Ising model, along every sequence of
scales, is a random tempered distribution `T` with the properties `TemperedOSProperties`. The tests
are all Schwartz functions on `ℝ³`:

* `analytic`: `z ↦ 𝔼 exp(∑ zⱼ T fⱼ)` is entire on `ℂⁿ`;
* `expMoment`: `𝔼 cosh(T f) ≤ exp((∫ f² + K (∫ |f|)²) / 2)`, one `K` for all limit fields;
* `schwinger`: `|𝔼 ∏ᵢ T fᵢ| ≤ 4 (k + 1)! ∏ᵢ (∫ fᵢ² + K (∫ |fᵢ|)²)^(1/2)`; the right side is
  continuous on the Schwartz space (`continuous_testSize`);
* `euclid`: the finite-dimensional laws are invariant under rotations, reflections, translations;
* `reflectionPositive`: reflection positivity in every plane, for all square integrable functions
  of finitely many `T fᵢ`, products included;
* `clustering`: all moments factorise when one group of tests is moved to infinity;
* `nonzero`: `T` is not zero.

Permutation symmetry of the moments is clear, since the `T fᵢ` are real random variables.

## What is not covered

* The `k`-point function is bounded on products `f₁ ⊗ ⋯ ⊗ f_k` only. That it is one tempered
  distribution on `ℝ^(3k)`, of linear growth, is proved in `LimitFieldSchwinger`.
* The regularity axiom of J. Glimm and A. Jaffe, *Quantum Physics*, is a bound of a specific form.
  `expMoment` has the square of `∫ |f|`, and is not claimed to imply it.
* No reconstruction theorem (a quantum field in Minkowski space) is proved.
* Uniqueness of the limit, scale invariance, conformal invariance, and that the law is not Gaussian
  are not proved.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology Finset SchwartzMap
open scoped CompactlySupported BoundedContinuousFunction InnerProductSpace ENNReal Matrix
open scoped ComplexOrder ComplexConjugate
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.Contact
open StatMech.Ising.Scaling.AngularInduction

variable {d : ℕ}

/-! ## Symmetries -/

/-- `z ↦ Oᵀ z` as a continuous linear equivalence. -/
noncomputable def rotCLE {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) :
    (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => Oᵀ *ᵥ z
      map_add' := fun x y => Matrix.mulVec_add _ x y
      map_smul' := fun r x => Matrix.mulVec_smul _ r x
      invFun := fun z => O *ᵥ z
      left_inv := fun z => by
        beta_reduce
        rw [Matrix.mulVec_mulVec, hO.mul_transpose, Matrix.one_mulVec]
      right_inv := fun z => by
        beta_reduce
        rw [Matrix.mulVec_mulVec, show Oᵀ * O = 1 from hO, Matrix.one_mulVec] }

lemma rotCLE_apply {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) (z : Fin d → ℝ) :
    rotCLE hO z = Oᵀ *ᵥ z := rfl

/-- The motion `f ↦ f(Oᵀ(· - b))` on Schwartz functions. -/
noncomputable def euclidS {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) (b : Fin d → ℝ) :
    𝓢(Fin d → ℝ, ℝ) →L[ℝ] 𝓢(Fin d → ℝ, ℝ) :=
  (compSubConstCLM ℝ b).comp (compCLMOfContinuousLinearEquiv ℝ (rotCLE hO))

lemma euclidS_apply {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) (b : Fin d → ℝ)
    (f : 𝓢(Fin d → ℝ, ℝ)) (z : Fin d → ℝ) : euclidS hO b f z = f (Oᵀ *ᵥ (z - b)) := rfl

/-- The reflection of a Schwartz function in the plane `{u · z = c}`, for a unit vector `u`. -/
noncomputable def reflectS (u : Fin d → ℝ) (c : ℝ) : 𝓢(Fin d → ℝ, ℝ) →L[ℝ] 𝓢(Fin d → ℝ, ℝ) :=
  euclidS (isOrth_house u) ((2 * c) • u)

lemma reflectS_apply {u : Fin d → ℝ} (hu : u ⬝ᵥ u = 1) (c : ℝ) (f : 𝓢(Fin d → ℝ, ℝ))
    (z : Fin d → ℝ) : reflectS u c f z = f (z - (2 * (u ⬝ᵥ z - c)) • u) := by
  rw [reflectS, euclidS_apply, house_transpose, house_mulVec, hu]
  congr 1
  ext i
  simp only [dotProduct_sub, dotProduct_smul, hu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

section Version

variable {μ : Measure (Test d → ℝ)} {T : (Test d → ℝ) → 𝓢(Fin d → ℝ, ℝ) →L[ℝ] ℝ}

/-- A symmetry of the law, acting on the tests by `A` and on Schwartz functions by `B`, acts on the
tempered version. -/
lemma IsTemperedVersion.ae_symm (h : IsTemperedVersion μ T) {A : Test d → Test d}
    (hA : MeasurePreserving (fun (X : Test d → ℝ) f => X (A f)) μ μ)
    (B : 𝓢(Fin d → ℝ, ℝ) →L[ℝ] 𝓢(Fin d → ℝ, ℝ))
    (hAB : ∀ (f : 𝓢(Fin d → ℝ, ℝ)) (g : Test d), (∀ x, f x = g x) → ∀ x, B f x = A g x)
    (f : 𝓢(Fin d → ℝ, ℝ)) : ∀ᵐ X ∂μ, T (fun g => X (A g)) f = T X (B f) := by
  obtain ⟨F, g, hF, hg, -⟩ := exists_approx f
  have h1 := hA.quasiMeasurePreserving.ae (h.ae_tendsto hF hg)
  have h2 := h.ae_tendsto (((B.continuous.tendsto f).comp hF)) (g := fun n => A (g n))
    fun n x => hAB _ _ (hg n) x
  filter_upwards [h1, h2] with X h3 h4
  exact tendsto_nhds_unique h3 h4

/-- The finite-dimensional laws of the tempered version are invariant under such symmetries. -/
lemma IsTemperedVersion.map_symm (h : IsTemperedVersion μ T) {A : Test d → Test d}
    (hA : MeasurePreserving (fun (X : Test d → ℝ) f => X (A f)) μ μ)
    (B : 𝓢(Fin d → ℝ, ℝ) →L[ℝ] 𝓢(Fin d → ℝ, ℝ))
    (hAB : ∀ (f : 𝓢(Fin d → ℝ, ℝ)) (g : Test d), (∀ x, f x = g x) → ∀ x, B f x = A g x)
    {k : ℕ} (f : Fin k → 𝓢(Fin d → ℝ, ℝ)) :
    μ.map (fun X i => T X (B (f i))) = μ.map fun X i => T X (f i) := by
  have hm : Measurable fun (X : Test d → ℝ) (i : Fin k) => T X (f i) :=
    Measurable.of_eval fun i => h.measurable (f i)
  have h1 : (fun (X : Test d → ℝ) (i : Fin k) => T X (B (f i))) =ᵐ[μ]
      fun X i => T (fun g => X (A g)) (f i) := by
    filter_upwards [ae_all_iff.mpr fun i => h.ae_symm hA B hAB (f i)] with X hX
    exact funext fun i => (hX i).symm
  rw [Measure.map_congr h1]
  conv_rhs => rw [← hA.map_eq]
  rw [Measure.map_map hm hA.measurable]
  rfl

/-- Joint almost sure approximation of finitely many Schwartz tests. -/
lemma IsTemperedVersion.exists_joint_approx (h : IsTemperedVersion μ T) {k : ℕ}
    (f : Fin k → 𝓢(Fin d → ℝ, ℝ)) : ∃ (F : ℕ → Fin k → 𝓢(Fin d → ℝ, ℝ)) (g : ℕ → Fin k → Test d),
      (∀ i, Tendsto (fun n => F n i) atTop (𝓝 (f i))) ∧ (∀ n i x, F n i x = g n i x) ∧
      (∀ n i x, |g n i x| ≤ |f i x|) ∧
      ∀ᵐ X ∂μ, Tendsto (fun n i => X (g n i)) atTop (𝓝 fun i => T X (f i)) := by
  choose F g hF hg hle using fun i => exists_approx (f i)
  refine ⟨fun n i => F i n, fun n i => g i n, hF, fun n i => hg i n, fun n i => hle i n, ?_⟩
  filter_upwards [ae_all_iff.mpr fun i => h.ae_tendsto (hF i) (hg i)] with X hX
  exact tendsto_pi_nhds.mpr hX

end Version

section Limit

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)}
  {T : (Test 3 → ℝ) → 𝓢(Fin 3 → ℝ, ℝ) →L[ℝ] ℝ}

lemma IsFieldLimit.measurePreserving_euclid (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : IsOrth O) (b : Fin 3 → ℝ) :
    MeasurePreserving (fun (X : Test 3 → ℝ) f => X (euclid hO b f))
      (μ : Measure (Test 3 → ℝ)) μ :=
  ⟨measurable_euclid hO b, h.map_euclid hφ hO b⟩

/-- **Euclidean invariance** of the tempered field. -/
theorem IsFieldLimit.tempered_euclid (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    (hT : IsTemperedVersion (μ : Measure (Test 3 → ℝ)) T) {O : Matrix (Fin 3) (Fin 3) ℝ}
    (hO : IsOrth O) (b : Fin 3 → ℝ) {k : ℕ} (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)) :
    (μ : Measure (Test 3 → ℝ)).map (fun X i => T X (euclidS hO b (f i))) =
      (μ : Measure (Test 3 → ℝ)).map fun X i => T X (f i) :=
  hT.map_symm (h.measurePreserving_euclid hφ hO b) (euclidS hO b)
    (fun f g hfg x => by rw [euclidS_apply, euclid_apply, hfg]) f

/-- **Reflection positivity** of the tempered field in every plane. -/
theorem IsFieldLimit.tempered_rp (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    (hT : IsTemperedVersion (μ : Measure (Test 3 → ℝ)) T) {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (c : ℝ) {k : ℕ} {f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)} (hf : ∀ i z, f i z ≠ 0 → c ≤ u ⬝ᵥ z)
    (F : (Fin k → ℝ) →ᵇ ℂ) :
    0 ≤ ∫ X, conj (F fun i => T X (reflectS u c (f i))) * F (fun i => T X (f i))
      ∂(μ : Measure (Test 3 → ℝ)) := by
  obtain ⟨P, g, hP, hg, hle, hlim⟩ := hT.exists_joint_approx f
  have hlim' : ∀ᵐ X ∂(μ : Measure (Test 3 → ℝ)), Tendsto (fun n i => X (reflect u c (g n i))) atTop
      (𝓝 fun i => T X (reflectS u c (f i))) := by
    have : ∀ i, ∀ᵐ X ∂(μ : Measure (Test 3 → ℝ)), Tendsto (fun n => X (reflect u c (g n i))) atTop
        (𝓝 (T X (reflectS u c (f i)))) := fun i =>
      hT.ae_tendsto (((reflectS u c).continuous.tendsto _).comp (hP i)) fun n x => by
        change reflectS u c (P n i) x = _
        rw [reflectS_apply hu, reflect_apply hu, hg]
    filter_upwards [ae_all_iff.mpr this] with X hX
    exact tendsto_pi_nhds.mpr hX
  refine ge_of_tendsto' (tendsto_integral_of_dominated_convergence (fun _ => ‖F‖ * ‖F‖)
    (F := fun n X => conj (F fun i => X (reflect u c (g n i))) * F (fun i => X (g n i)))
    (fun n => ?_) (integrable_const _) (fun n => Eventually.of_forall fun X => ?_) ?_)
    fun n => h.rp hφ hu c (f := g n) (fun i z hz => hf i z fun h0 => hz ?_) F
  · exact (aestronglyMeasurable_coords _ _ (Complex.continuous_conj.comp F.continuous)).mul
      (aestronglyMeasurable_coords _ _ F.continuous)
  · rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (F.norm_coe_le_norm _) (F.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  · filter_upwards [hlim, hlim'] with X h1 h2
    exact (((Complex.continuous_conj.comp F.continuous).tendsto _).comp h2).mul
      ((F.continuous.tendsto _).comp h1)
  · have := hle n i z
    rw [h0, abs_zero] at this
    exact abs_nonpos_iff.mp this

/-- **Reflection positivity for square integrable functions**, such as products and polynomials of
the `T fᵢ`: the condition of `tempered_rp` without the boundedness. -/
theorem IsFieldLimit.tempered_rp_L2 (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    (hT : IsTemperedVersion (μ : Measure (Test 3 → ℝ)) T) {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (c : ℝ) {k : ℕ} {f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)} (hf : ∀ i z, f i z ≠ 0 → c ≤ u ⬝ᵥ z)
    {F : (Fin k → ℝ) → ℂ} (hF : Measurable F)
    (hF2 : MemLp (fun X => F fun i => T X (f i)) 2 (μ : Measure (Test 3 → ℝ))) :
    0 ≤ ∫ X, conj (F fun i => T X (reflectS u c (f i))) * F (fun i => T X (f i))
      ∂(μ : Measure (Test 3 → ℝ)) := by
  set ν := (μ : Measure (Test 3 → ℝ)).map fun X i => T X (f i) with hν
  have hA : MeasurePreserving (fun X i => T X (f i)) (μ : Measure (Test 3 → ℝ)) ν :=
    ⟨Measurable.of_eval fun i => hT.measurable (f i), rfl⟩
  have hB : MeasurePreserving (fun X i => T X (reflectS u c (f i))) (μ : Measure (Test 3 → ℝ)) ν :=
    ⟨Measurable.of_eval fun i => hT.measurable (reflectS u c (f i)),
      h.tempered_euclid hφ hT (isOrth_house u) ((2 * c) • u) f⟩
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  have hFν : MemLp F 2 ν :=
    (memLp_map_measure_iff hF.aestronglyMeasurable hA.aemeasurable).mpr hF2
  let UA := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ hA
  let UB := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ hB
  have key : ∀ {P : (Fin k → ℝ) → ℂ} (hP : MemLp P 2 ν), ⟪UB (hP.toLp P), UA (hP.toLp P)⟫_ℂ =
      ∫ X, conj (P fun i => T X (reflectS u c (f i))) * P (fun i => T X (f i))
        ∂(μ : Measure (Test 3 → ℝ)) := fun {P} hP => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving (hP.toLp P) hA,
      Lp.coeFn_compMeasurePreserving (hP.toLp P) hB,
      hA.quasiMeasurePreserving.ae hP.coeFn_toLp,
      hB.quasiMeasurePreserving.ae hP.coeFn_toLp] with X h1 h2 h3 h4
    have e1 : UA (hP.toLp P) X = P fun i => T X (f i) := h1.trans h3
    have e2 : UB (hP.toLp P) X = P fun i => T X (reflectS u c (f i)) := h2.trans h4
    rw [e1, e2, RCLike.inner_apply, mul_comm]
  have hall : ∀ P : Lp ℂ 2 ν, 0 ≤ ⟪UB P, UA P⟫_ℂ := fun P => by
    refine (BoundedContinuousFunction.toLp_denseRange (p := 2) (E := ℂ) ν ℂ
      ENNReal.ofNat_ne_top).induction_on P
      (isClosed_le continuous_const (UB.continuous.inner UA.continuous)) fun Q => ?_
    have h1 : MemLp Q 2 ν := MemLp.of_bound Q.continuous.aestronglyMeasurable ‖Q‖
      (Eventually.of_forall Q.norm_coe_le_norm)
    have h2 : BoundedContinuousFunction.toLp 2 ν ℂ Q = h1.toLp Q :=
      Lp.ext ((BoundedContinuousFunction.coeFn_toLp 2 ν ℂ Q).trans h1.coeFn_toLp.symm)
    rw [h2, key h1]
    exact h.tempered_rp hφ hT hu c hf Q
  rw [← key hFν]
  exact hall _

/-- **The tempered field is not zero.** -/
theorem IsFieldLimit.tempered_nonzero (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    (hT : IsTemperedVersion (μ : Measure (Test 3 → ℝ)) T) :
    ∃ f, 8 ≤ ∫ X, T X f ^ 2 ∂(μ : Measure (Test 3 → ℝ)) := by
  let b : ContDiffBump (0 : Fin 3 → ℝ) := ⟨2, 3, two_pos, by norm_num⟩
  let g : Test 3 := ⟨⟨b, b.continuous⟩, b.hasCompactSupport⟩
  refine ⟨b.hasCompactSupport.toSchwartzMap b.contDiff, ?_⟩
  refine (h.second_moment_ge hφ (f := g) (fun y => b.nonneg) fun y hy =>
    b.one_of_mem_closedBall ?_).trans_eq (integral_congr_ae ?_)
  · rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg zero_le_two).mpr hy
  · filter_upwards [hT.ae_eq (b.hasCompactSupport.toSchwartzMap b.contDiff) g fun x => rfl]
      with X hX
    rw [hX]

/-- **Clustering** of the tempered field, for square integrable functions of finitely many
Schwartz tests. -/
theorem IsFieldLimit.tempered_mixing (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop)
    (hT : IsTemperedVersion (μ : Measure (Test 3 → ℝ)) T) {k l : ℕ}
    (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)) (g : Fin l → 𝓢(Fin 3 → ℝ, ℝ)) {G : (Fin k → ℝ) → ℝ}
    {H : (Fin l → ℝ) → ℝ}
    (hG : MemLp (fun X => G fun i => T X (f i)) 2 (μ : Measure (Test 3 → ℝ)))
    (hH : MemLp (fun X => H fun i => T X (g i)) 2 (μ : Measure (Test 3 → ℝ))) :
    Tendsto (fun b => ∫ X, G (fun i => T X (f i)) * H (fun j => T X (compSubConstCLM ℝ b (g j)))
        ∂(μ : Measure (Test 3 → ℝ))) (cocompact (Fin 3 → ℝ))
      (𝓝 ((∫ X, G (fun i => T X (f i)) ∂(μ : Measure (Test 3 → ℝ))) *
        ∫ X, H (fun j => T X (g j)) ∂(μ : Measure (Test 3 → ℝ)))) := by
  refine (h.mixing_L2 hφ hG hH).congr fun b => integral_congr_ae ?_
  have h1 : ∀ j, ∀ᵐ X ∂(μ : Measure (Test 3 → ℝ)), T (shift b X) (g j) =
      T X (compSubConstCLM ℝ b (g j)) := fun j =>
    hT.ae_symm (h.measurePreserving_shift two_lt_three hφ b) (compSubConstCLM ℝ b)
      (fun f g hfg x => by rw [compSubConstCLM_apply, translate_apply, hfg]) (g j)
  filter_upwards [ae_all_iff.mpr h1] with X hX
  simp only [hX]

end Limit

/-! ## Moments of Schwartz tests -/

lemma testSize_smul (K a : ℝ) (f : 𝓢(Fin d → ℝ, ℝ)) :
    testSize K (a • f : 𝓢(Fin d → ℝ, ℝ)) = a ^ 2 * testSize K f := by
  simp only [testSize, _root_.smul_apply, smul_eq_mul, mul_pow, abs_mul, integral_const_mul,
    sq_abs]
  ring

/-- The size `∫ f² + K (∫ |f|)²` is continuous on the Schwartz space. -/
lemma continuous_testSize (K : ℝ) : Continuous fun f : 𝓢(Fin d → ℝ, ℝ) => testSize K f := by
  have h1 : ∀ f : 𝓢(Fin d → ℝ, ℝ), ∫ y, f y ^ 2 = ‖f.toLp 2 volume‖ ^ 2 := fun f => by
    rw [StatMech.RandomFunctional.sq_norm_eq_integral]
    exact integral_congr_ae ((f.coeFn_toLp 2 volume).mono fun x hx => by simp only [hx])
  have h2 : ∀ f : 𝓢(Fin d → ℝ, ℝ), ∫ y, |f y| = ‖f.toLp 1 volume‖ := fun f => by
    rw [norm_toLp_one]; rfl
  simp only [testSize, h1, h2]
  fun_prop

/-- The bounds on the exponential moments: what the regularity statements use. -/
def CoshBound (K : ℝ) (μ : Measure (Test d → ℝ))
    (T : (Test d → ℝ) → 𝓢(Fin d → ℝ, ℝ) →L[ℝ] ℝ) : Prop :=
  ∀ f, Integrable (fun X => Real.cosh (T X f)) μ ∧
    ∫ X, Real.cosh (T X f) ∂μ ≤ Real.exp (testSize K f / 2)

section Cosh

variable {K : ℝ} {μ : Measure (Test d → ℝ)} [IsProbabilityMeasure μ]
  {T : (Test d → ℝ) → 𝓢(Fin d → ℝ, ℝ) →L[ℝ] ℝ}

lemma abs_pow_le_cosh (t : ℝ) (k : ℕ) : |t| ^ k ≤ k.factorial * (2 * Real.cosh t) := by
  have h1 : |t| ^ k / (k.factorial : ℝ) ≤ Real.exp |t| := Real.pow_div_factorial_le_exp _
    (abs_nonneg _) _
  have h2 : Real.exp |t| ≤ 2 * Real.cosh t := by
    rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|t|)]
  rw [div_le_iff₀ (by positivity)] at h1
  calc _ ≤ Real.exp |t| * k.factorial := h1
    _ ≤ 2 * Real.cosh t * k.factorial := by gcongr
    _ = _ := mul_comm _ _

lemma abs_prod_le_cosh {k : ℕ} (a : Fin k → ℝ) :
    |∏ i, a i| ≤ 1 + ∑ i, k.factorial * (2 * Real.cosh (a i)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨i0, -, hi0⟩ := exists_max_image univ (fun i => |a i|) univ_nonempty
  have h1 : |∏ i, a i| ≤ |a i0| ^ k := by
    rw [abs_prod]
    calc ∏ i, |a i| ≤ ∏ _i : Fin k, |a i0| :=
          prod_le_prod₀ (fun i _ => abs_nonneg _) fun i hi => hi0 i hi
      _ = |a i0| ^ k := by simp
  have h2 := single_le_sum (f := fun i => (k.factorial : ℝ) * (2 * Real.cosh (a i)))
    (fun i _ => by have := Real.cosh_pos (a i); positivity) (mem_univ i0)
  linarith [abs_pow_le_cosh (a i0) k]

lemma CoshBound.integrable_prod (hc : CoshBound K μ T) (hT : IsTemperedVersion μ T) {k : ℕ}
    (f : Fin k → 𝓢(Fin d → ℝ, ℝ)) : Integrable (fun X => ∏ i, T X (f i)) μ := by
  refine Integrable.mono' (g := fun X => 1 + ∑ i, k.factorial * (2 * Real.cosh (T X (f i))))
    ((integrable_const (1 : ℝ)).add (integrable_finsetSum univ fun i _ =>
      ((hc (f i)).1.const_mul 2).const_mul _))
    (Finset.measurable_fun_prod _ fun i _ => hT.measurable (f i)).aestronglyMeasurable
    (Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs]
  exact abs_prod_le_cosh fun i => T X (f i)

lemma CoshBound.memLp_prod (hc : CoshBound K μ T) (hT : IsTemperedVersion μ T) {k : ℕ}
    (f : Fin k → 𝓢(Fin d → ℝ, ℝ)) : MemLp (fun X => ∏ i, T X (f i)) 2 μ := by
  refine (memLp_two_iff_integrable_sq (hc.integrable_prod hT f).aestronglyMeasurable).mpr ?_
  refine (hc.integrable_prod hT (Fin.append f f)).congr (Eventually.of_forall fun X => ?_)
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, sq]

/-- A Schwartz function of size zero is zero. -/
lemma eq_zero_of_testSize {K : ℝ} (hK : 0 ≤ K) {f : 𝓢(Fin d → ℝ, ℝ)} (h : testSize K f = 0) :
    f = 0 := by
  have h1 : 0 ≤ ∫ y, f y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h2 : 0 ≤ K * (∫ y, |f y|) ^ 2 := by positivity
  have h3 : ∫ y, f y ^ 2 = 0 := by unfold testSize at h; linarith
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (f.memLp 2 volume).integrable_sq] at h3
  have h4 := (Continuous.ae_eq_iff_eq volume (f.continuous.pow 2) continuous_zero).mp h3
  ext x
  exact pow_eq_zero_iff two_ne_zero |>.mp (congrFun h4 x)

/-- **Schwinger functions are tempered, with factorial growth**:
`|𝔼 ∏ᵢ T fᵢ| ≤ 4 (k + 1)! ∏ᵢ (∫ fᵢ² + K (∫ |fᵢ|)²)^(1/2)`. -/
theorem CoshBound.abs_schwinger_le (hc : CoshBound K μ T) (hK : 0 ≤ K) {k : ℕ}
    (f : Fin k → 𝓢(Fin d → ℝ, ℝ)) :
    |∫ X, ∏ i, T X (f i) ∂μ| ≤ 4 * (k + 1).factorial * ∏ i, √(testSize K (f i)) := by
  by_cases h0 : ∃ i, testSize K (f i) = 0
  · obtain ⟨i, hi⟩ := h0
    have : ∀ X, ∏ i, T X (f i) = 0 := fun X =>
      prod_eq_zero (mem_univ i) (by rw [eq_zero_of_testSize hK hi, map_zero])
    simp only [this, integral_zero, abs_zero]
    positivity
  push Not at h0
  have hp : ∀ i, 0 < √(testSize K (f i)) := fun i =>
    Real.sqrt_pos.mpr ((testSize_nonneg hK _).lt_of_ne' (h0 i))
  set g : Fin k → 𝓢(Fin d → ℝ, ℝ) := fun i => (√(testSize K (f i)))⁻¹ • f i
  have hg : ∀ i, testSize K (g i) = 1 := fun i => by
    rw [testSize_smul, inv_pow, Real.sq_sqrt (testSize_nonneg hK _), inv_mul_cancel₀ (h0 i)]
  have e : ∀ X, ∏ i, T X (f i) = (∏ i, √(testSize K (f i))) * ∏ i, T X (g i) := fun X => by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ (hp i).ne']
  simp only [e]
  rw [integral_const_mul, abs_mul, abs_of_nonneg (prod_nonneg fun i _ => (hp i).le), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => (hp i).le)
  have he : Real.exp (1 / 2) ≤ 2 := by
    rw [← Real.le_log_iff_exp_le two_pos]; linarith [Real.log_two_gt_d9]
  have hb : ∀ i, ∫ X, Real.cosh (T X (g i)) ∂μ ≤ 2 := fun i => by
    have := (hc (g i)).2
    rw [hg] at this
    exact this.trans he
  have hint : Integrable (fun X => 1 + ∑ i, k.factorial * (2 * Real.cosh (T X (g i)))) μ :=
    (integrable_const (1 : ℝ)).add (integrable_finsetSum univ fun i _ =>
      ((hc (g i)).1.const_mul 2).const_mul _)
  calc |∫ X, ∏ i, T X (g i) ∂μ| ≤ ∫ X, |∏ i, T X (g i)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ X, (1 + ∑ i, k.factorial * (2 * Real.cosh (T X (g i)))) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hint
          (Eventually.of_forall fun X => abs_prod_le_cosh _)
    _ = 1 + ∑ i, k.factorial * (2 * ∫ X, Real.cosh (T X (g i)) ∂μ) := by
        rw [integral_add (integrable_const _) (integrable_finsetSum univ fun i _ =>
          ((hc (g i)).1.const_mul 2).const_mul _), integral_finsetSum _ fun i _ =>
          ((hc (g i)).1.const_mul 2).const_mul _]
        simp only [integral_const_mul]
        simp
    _ ≤ 1 + ∑ _i : Fin k, k.factorial * (2 * 2 : ℝ) := by
        gcongr with i; exact hb i
    _ ≤ 4 * (k + 1).factorial := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ]
        have : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
        push_cast
        nlinarith

/-! ## Analyticity of the generating function -/

lemma exp_sum_abs_le {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (y : Fin n → ℝ) :
    Real.exp (C * ∑ j, |y j|) ≤ 1 + ∑ j, 2 * Real.cosh (n * C * y j) := by
  have hpos : ∀ j, 0 ≤ 2 * Real.cosh (n * C * y j) := fun j => by
    have := Real.cosh_pos (n * C * y j); positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i0, -, hi0⟩ := exists_max_image univ (fun i => |y i|) univ_nonempty
  have h1 : ∑ j, |y j| ≤ n * |y i0| := by
    simpa using sum_le_card_nsmul univ (fun j => |y j|) |y i0| fun j hj => hi0 j hj
  have h2 : Real.exp |n * C * y i0| ≤ 2 * Real.cosh (n * C * y i0) := by
    rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|n * C * y i0|)]
  have h3 : C * ∑ j, |y j| ≤ |n * C * y i0| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ n * C)]
    calc _ ≤ C * (n * |y i0|) := by gcongr
      _ = _ := by ring
  have h4 := single_le_sum (fun i _ => hpos i) (mem_univ i0)
  linarith [Real.exp_le_exp.mpr h3]

lemma CoshBound.integrable_exp (hc : CoshBound K μ T) (hT : IsTemperedVersion μ T) {n : ℕ}
    (f : Fin n → 𝓢(Fin d → ℝ, ℝ)) {C : ℝ} (hC : 0 ≤ C) :
    Integrable (fun X => Real.exp (C * ∑ j, |T X (f j)|)) μ := by
  have hi : ∀ j, Integrable (fun X => 2 * Real.cosh (n * C * T X (f j))) μ := fun j => by
    have := (hc ((n * C) • f j)).1.const_mul 2
    simpa only [map_smul, smul_eq_mul] using this
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add (integrable_finsetSum univ fun j _ =>
    hi j)) ?_ (Eventually.of_forall fun X => ?_)
  · have : ∀ j, Measurable fun X => |T X (f j)| := fun j => (hT.measurable (f j)).abs
    exact (Real.measurable_exp.comp ((Finset.measurable_fun_sum _ fun j _ => this j).const_mul
      C)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact exp_sum_abs_le hC _

/-- **The generating function `z ↦ 𝔼 exp(∑ⱼ zⱼ T fⱼ)` is entire** on `ℂⁿ`. -/
theorem CoshBound.differentiable_genFun (hc : CoshBound K μ T) (hT : IsTemperedVersion μ T)
    {n : ℕ} (f : Fin n → 𝓢(Fin d → ℝ, ℝ)) :
    Differentiable ℂ fun z : Fin n → ℂ => ∫ X, Complex.exp (∑ j, z j * (T X (f j) : ℂ)) ∂μ := by
  intro z
  let ℓ : (Test d → ℝ) → (Fin n → ℂ) →L[ℂ] ℂ := fun X =>
    ∑ j, (T X (f j) : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j
  have hℓ : ∀ X w, ℓ X w = ∑ j, w j * (T X (f j) : ℂ) := fun X w => by
    simp only [ℓ, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
  have hℓn : ∀ X w, ‖ℓ X w‖ ≤ ‖w‖ * ∑ j, |T X (f j)| := fun X w => by
    rw [hℓ, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm w j) (abs_nonneg _)
  have hℓm : AEStronglyMeasurable ℓ μ := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
    exact (Complex.measurable_ofReal.comp (hT.measurable (f j))).aestronglyMeasurable.smul_const _
  have hem : ∀ w, AEStronglyMeasurable (fun X => Complex.exp (ℓ X w)) μ := fun w =>
    Complex.continuous_exp.comp_aestronglyMeasurable
      ((ContinuousLinearMap.apply ℂ ℂ w).continuous.comp_aestronglyMeasurable hℓm)
  have hen : ∀ X w {R : ℝ}, ‖w‖ ≤ R → ‖Complex.exp (ℓ X w)‖ ≤
      Real.exp (R * ∑ j, |T X (f j)|) := fun X w R hR => by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((hℓn X w).trans ?_))
    exact mul_le_mul_of_nonneg_right hR (sum_nonneg fun _ _ => abs_nonneg _)
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (μ := μ) (x₀ := z)
    (F := fun w X => Complex.exp (ℓ X w)) (F' := fun w X => Complex.exp (ℓ X w) • ℓ X)
    (bound := fun X => Real.exp ((‖z‖ + 2) * ∑ j, |T X (f j)|))
    (Metric.ball_mem_nhds z one_pos) (Eventually.of_forall hem)
    ((hc.integrable_exp hT f (norm_nonneg z)).mono' (hem z)
      (Eventually.of_forall fun X => hen X z le_rfl))
    ((hem z).smul hℓm) (Eventually.of_forall fun X w hw => ?_)
    (hc.integrable_exp hT f (by positivity)) (Eventually.of_forall fun X w _ => ?_)
  · have := key.differentiableAt
    simpa only [hℓ] using this
  · have hS : 0 ≤ ∑ j, |T X (f j)| := sum_nonneg fun _ _ => abs_nonneg _
    have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
      have h1 := norm_sub_norm_le w z
      have h2 : ‖w - z‖ < 1 := by rwa [← dist_eq_norm]
      linarith
    have h3 : ‖ℓ X‖ ≤ ∑ j, |T X (f j)| :=
      ContinuousLinearMap.opNorm_le_bound _ hS fun w => (hℓn X w).trans_eq (mul_comm _ _)
    rw [norm_smul]
    calc _ ≤ Real.exp ((‖z‖ + 1) * ∑ j, |T X (f j)|) * Real.exp (∑ j, |T X (f j)|) := by
          gcongr
          · exact hen X w hw'
          · exact h3.trans (by linarith [Real.add_one_le_exp (∑ j, |T X (f j)|)])
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · exact (Complex.hasDerivAt_exp _).comp_hasFDerivAt w (ℓ X).hasFDerivAt

end Cosh

/-! ## The collected theorem -/

/-- What is proved about the tempered version `T` of a limit field `μ` of the critical 3D Ising
model, with the constant `K` of the moment bounds. -/
structure TemperedOSProperties (K : ℝ) (μ : Measure (Test 3 → ℝ))
    (T : (Test 3 → ℝ) → 𝓢(Fin 3 → ℝ, ℝ) →L[ℝ] ℝ) : Prop where
  /-- `T` is a version of the field, as a random tempered distribution. -/
  version : IsTemperedVersion μ T
  /-- Analyticity: `z ↦ 𝔼 exp(∑ zⱼ T fⱼ)` is entire. -/
  analytic : ∀ (n : ℕ) (f : Fin n → 𝓢(Fin 3 → ℝ, ℝ)),
    Differentiable ℂ fun z : Fin n → ℂ => ∫ X, Complex.exp (∑ j, z j * (T X (f j) : ℂ)) ∂μ
  /-- Exponential moments, `𝔼 cosh(T f) ≤ exp((∫ f² + K (∫ |f|)²) / 2)`. -/
  expMoment : CoshBound K μ T
  /-- The moments exist, are continuous in each test, and grow at most factorially. -/
  schwinger : ∀ (k : ℕ) (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)), Integrable (fun X => ∏ i, T X (f i)) μ ∧
    |∫ X, ∏ i, T X (f i) ∂μ| ≤ 4 * (k + 1).factorial * ∏ i, √(testSize K (f i))
  /-- Euclidean invariance (rotations, reflections, translations). -/
  euclid : ∀ (O : Matrix (Fin 3) (Fin 3) ℝ) (hO : IsOrth O) (b : Fin 3 → ℝ) (k : ℕ)
    (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)),
    μ.map (fun X i => T X (euclidS hO b (f i))) = μ.map fun X i => T X (f i)
  /-- Reflection positivity in every plane `{u · z = c}`, for square integrable functions of
  finitely many `T fᵢ`. -/
  reflectionPositive : ∀ (u : Fin 3 → ℝ), u ⬝ᵥ u = 1 → ∀ (c : ℝ) (k : ℕ)
    (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)), (∀ i z, f i z ≠ 0 → c ≤ u ⬝ᵥ z) →
    ∀ F : (Fin k → ℝ) → ℂ, Measurable F → MemLp (fun X => F fun i => T X (f i)) 2 μ →
    0 ≤ ∫ X, conj (F fun i => T X (reflectS u c (f i))) * F (fun i => T X (f i)) ∂μ
  /-- Clustering of the moments. The law is also mixing, see `IsFieldLimit.mixing`. -/
  clustering : ∀ (k l : ℕ) (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)) (g : Fin l → 𝓢(Fin 3 → ℝ, ℝ)),
    Tendsto (fun b => ∫ X, (∏ i, T X (f i)) * ∏ j, T X (compSubConstCLM ℝ b (g j)) ∂μ)
      (cocompact (Fin 3 → ℝ)) (𝓝 ((∫ X, ∏ i, T X (f i) ∂μ) * ∫ X, ∏ j, T X (g j) ∂μ))
  /-- The field is not zero. -/
  nonzero : ∃ f, 8 ≤ ∫ X, T X f ^ 2 ∂μ

/-- **Every limit field of the critical 3D Ising model is a random tempered distribution with the
properties `TemperedOSProperties`**, with one constant `K` for all limit fields. Every sequence of
scales has a subsequence with a limit field (`exists_isFieldLimit`). -/
theorem limitField_tempered : ∃ K : ℝ, 0 < K ∧
    ∀ {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)}, IsFieldLimit φ μ →
      Tendsto φ atTop atTop → ∃ T, TemperedOSProperties K (μ : Measure (Test 3 → ℝ)) T := by
  obtain ⟨K, hK, hcosh⟩ := exists_tempered_cosh_le
  refine ⟨K, hK, fun {φ μ} h hφ => ?_⟩
  obtain ⟨T, hT⟩ := h.exists_temperedVersion hφ
  have hc : CoshBound K (μ : Measure (Test 3 → ℝ)) T := hcosh h hφ T hT
  exact ⟨T,
    { version := hT
      analytic := fun n f => hc.differentiable_genFun hT f
      expMoment := hc
      schwinger := fun k f => ⟨hc.integrable_prod hT f, hc.abs_schwinger_le hK.le f⟩
      euclid := fun O hO b k f => h.tempered_euclid hφ hT hO b f
      reflectionPositive := fun u hu c k f hf F hF hF2 => h.tempered_rp_L2 hφ hT hu c hf hF hF2
      clustering := fun k l f g => h.tempered_mixing hφ hT f g (G := fun v => ∏ i, v i)
        (H := fun v => ∏ i, v i) (hc.memLp_prod hT f) (hc.memLp_prod hT g)
      nonzero := h.tempered_nonzero hφ hT }⟩

end StatMech.Ising.Scaling.Field
