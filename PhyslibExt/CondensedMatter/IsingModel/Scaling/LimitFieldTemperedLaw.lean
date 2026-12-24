/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldMixing
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldTempered

/-!
# Versions of the Limit Field as a Random Tempered Distribution

* `IsTemperedVersion μ T`: `T` is a random tempered distribution that agrees with the field `μ` on
  compactly supported Schwartz functions. Two versions agree almost surely on every Schwartz
  function (`IsTemperedVersion.unique`).
* `IsFieldLimit.exists_temperedVersion`: **every limit field of the critical 3D Ising model has a
  tempered version**, along every sequence of scales.
* `exists_tempered_cosh_le`: `𝔼 cosh(T f) ≤ exp((∫ f² + K (∫ |f|)²) / 2)` for every Schwartz
  function `f`, with one constant `K` for all limit fields.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology Finset SchwartzMap
open scoped CompactlySupported BoundedContinuousFunction InnerProductSpace ENNReal
open StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.AngularInduction

variable {d : ℕ}

/-- `T` is a version of the field `μ` as a random tempered distribution: every `T · f` is
measurable, and `T X f = X f` almost surely for every compactly supported Schwartz function `f`. -/
structure IsTemperedVersion (μ : Measure (Test d → ℝ))
    (T : (Test d → ℝ) → 𝓢(Fin d → ℝ, ℝ) →L[ℝ] ℝ) : Prop where
  /-- Measurability. -/
  measurable : ∀ f, Measurable fun X => T X f
  /-- The two fields agree on common tests. -/
  ae_eq : ∀ (f : 𝓢(Fin d → ℝ, ℝ)) (g : Test d), (∀ x, f x = g x) → ∀ᵐ X ∂μ, T X f = X g

/-! ## Approximation by compactly supported tests -/

open scoped ContDiff in
/-- Every Schwartz function is a limit, in the Schwartz space, of compactly supported ones that it
dominates. -/
lemma exists_approx (f : 𝓢(Fin d → ℝ, ℝ)) : ∃ (F : ℕ → 𝓢(Fin d → ℝ, ℝ)) (g : ℕ → Test d),
    Tendsto F atTop (𝓝 f) ∧ (∀ n x, F n x = g n x) ∧ ∀ n x, |g n x| ≤ |f x| := by
  let b : ContDiffBump (0 : Fin d → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, ε n ≠ 0 := fun n => by positivity
  have hcs : ∀ n, HasCompactSupport fun x => b (ε n • x) := fun n =>
    b.hasCompactSupport.comp_smul (hε n)
  have hsm : ∀ n, ContDiff ℝ ∞ fun x => b (ε n • x) := fun n =>
    b.contDiff.comp (contDiff_const_smul _)
  have hF : ∀ n x, smulLeftCLM ℝ (fun x => b (ε n • x)) f x = b (ε n • x) * f x := fun n x => by
    rw [smulLeftCLM_apply_apply ((hcs n).hasTemperateGrowth (hsm n)), smul_eq_mul]
  refine ⟨fun n => smulLeftCLM ℝ (fun x => b (ε n • x)) f,
    fun n => ⟨⟨fun x => b (ε n • x) * f x, (hsm n).continuous.mul f.continuous⟩,
      (hcs n).mul_right⟩, ?_, hF, fun n x => ?_⟩
  · exact (tendsto_smulLeftCLM_comp_smul b.contDiff b.hasCompactSupport b.eventuallyEq_one f).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · change |b (ε n • x) * f x| ≤ _
    rw [abs_mul, abs_of_nonneg b.nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) b.le_one

section Version

variable {μ : Measure (Test d → ℝ)} {T : (Test d → ℝ) → 𝓢(Fin d → ℝ, ℝ) →L[ℝ] ℝ}

/-- If the compactly supported `F n → f` then `X (g n) → T X f` almost surely. -/
lemma IsTemperedVersion.ae_tendsto (h : IsTemperedVersion μ T) {f : 𝓢(Fin d → ℝ, ℝ)}
    {F : ℕ → 𝓢(Fin d → ℝ, ℝ)} {g : ℕ → Test d} (hF : Tendsto F atTop (𝓝 f))
    (hg : ∀ n x, F n x = g n x) :
    ∀ᵐ X ∂μ, Tendsto (fun n => X (g n)) atTop (𝓝 (T X f)) := by
  filter_upwards [ae_all_iff.mpr fun n => h.ae_eq (F n) (g n) (hg n)] with X hX
  simp only [← hX]
  exact ((T X).continuous.tendsto f).comp hF

/-- Two versions agree almost surely on every Schwartz function. -/
theorem IsTemperedVersion.unique (h : IsTemperedVersion μ T)
    {T' : (Test d → ℝ) → 𝓢(Fin d → ℝ, ℝ) →L[ℝ] ℝ} (h' : IsTemperedVersion μ T')
    (f : 𝓢(Fin d → ℝ, ℝ)) : ∀ᵐ X ∂μ, T X f = T' X f := by
  obtain ⟨F, g, hF, hg, -⟩ := exists_approx f
  filter_upwards [h.ae_tendsto hF hg, h'.ae_tendsto hF hg] with X h1 h2
  exact tendsto_nhds_unique h1 h2

/-! ## Moments -/

lemma integral_mono_of_abs_le {f : 𝓢(Fin d → ℝ, ℝ)} {g : Test d} (h : ∀ x, |g x| ≤ |f x|) :
    (∫ x, g x ^ 2 ≤ ∫ x, f x ^ 2) ∧ ∫ x, |g x| ≤ ∫ x, |f x| :=
  ⟨integral_mono (memLp_test g 2).integrable_sq (f.memLp 2 volume).integrable_sq fun x =>
      sq_le_sq.mpr (h x),
    integral_mono (memLp_one_iff_integrable.mp (memLp_test g 1)).abs f.integrable.abs h⟩

/-- The size of a Schwartz test in the moment bounds, `∫ f² + K (∫ |f|)²`. -/
noncomputable def testSize (K : ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (∫ y, f y ^ 2) + K * (∫ y, |f y|) ^ 2

lemma testSize_nonneg {K : ℝ} (hK : 0 ≤ K) (f : (Fin d → ℝ) → ℝ) : 0 ≤ testSize K f :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)

/-- Even moments pass to Schwartz tests. -/
lemma IsTemperedVersion.even_moment (h : IsTemperedVersion μ T) {K : ℝ} (hK : 0 ≤ K) (m : ℕ)
    {c : ℝ} (hc : 0 ≤ c) (hi : ∀ g : Test d, Integrable (fun X : Test d → ℝ => X g ^ (2 * m)) μ)
    (hb : ∀ g : Test d, ∫ X, X g ^ (2 * m) ∂μ ≤ c * testSize K g ^ m) (f : 𝓢(Fin d → ℝ, ℝ)) :
    Integrable (fun X => T X f ^ (2 * m)) μ ∧
      ∫ X, T X f ^ (2 * m) ∂μ ≤ c * testSize K f ^ m := by
  obtain ⟨F, g, hF, hg, hle⟩ := exists_approx f
  have hs := testSize_nonneg hK f
  have hpos : ∀ t : ℝ, 0 ≤ t ^ (2 * m) := fun t => by rw [pow_mul]; positivity
  have h1 : ∀ n, ∫⁻ X, ENNReal.ofReal (X (g n) ^ (2 * m)) ∂μ ≤
      ENNReal.ofReal (c * testSize K f ^ m) := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (Eventually.of_forall fun _ => hpos _)]
    refine ENNReal.ofReal_le_ofReal ((hb (g n)).trans ?_)
    obtain ⟨h1, h2⟩ := integral_mono_of_abs_le (hle n)
    have h3 : 0 ≤ ∫ x, |g n x| := integral_nonneg fun _ => abs_nonneg _
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (testSize_nonneg hK _) ?_ m) hc
    unfold testSize
    gcongr
  have h2 : ∫⁻ X, ENNReal.ofReal (T X f ^ (2 * m)) ∂μ ≤ ENNReal.ofReal (c * testSize K f ^ m) := by
    calc _ = ∫⁻ X, liminf (fun n => ENNReal.ofReal (X (g n) ^ (2 * m))) atTop ∂μ := by
          refine lintegral_congr_ae ((h.ae_tendsto hF hg).mono fun X hX => ?_)
          exact ((ENNReal.continuous_ofReal.tendsto _).comp (hX.pow (2 * m))).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ X, ENNReal.ofReal (X (g n) ^ (2 * m)) ∂μ) atTop :=
          lintegral_liminf_le fun n =>
            ((measurable_pi_apply (g n)).pow_const _).ennreal_ofReal
      _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb => by
          obtain ⟨n, hn⟩ := hb.exists
          exact hn.trans (h1 n)
  have h3 : Integrable (fun X => T X f ^ (2 * m)) μ :=
    ⟨((h.measurable f).pow_const _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => hpos _)).mpr
        (h2.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨h3, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall fun _ => hpos _)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2

end Version

/-- Gaussian bounds on the even moments give a Gaussian bound on the exponential moments. -/
lemma integral_cosh_le_of_even_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : Measurable Y) {q : ℝ} (hq : 0 ≤ q) (hi : ∀ m, Integrable (fun ω => Y ω ^ (2 * m)) μ)
    (hb : ∀ m, ∫ ω, Y ω ^ (2 * m) ∂μ ≤ ((2 * m - 1).doubleFactorial : ℝ) * q ^ m) :
    Integrable (fun ω => Real.cosh (Y ω)) μ ∧ ∫ ω, Real.cosh (Y ω) ∂μ ≤ Real.exp (q / 2) := by
  have hpos : ∀ (m : ℕ) (t : ℝ), 0 ≤ t ^ (2 * m) / ((2 * m).factorial : ℝ) := fun m t => by
    rw [pow_mul]; positivity
  have hfac : ∀ m : ℕ, ((2 * m).factorial : ℝ) =
      ((2 * m - 1).doubleFactorial : ℝ) * (2 ^ m * (m.factorial : ℝ)) := fun m => by
    rcases m with _ | m
    · simp
    · have h1 := Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
      have h2 := Nat.doubleFactorial_two_mul (m + 1)
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring] at h2 ⊢
      rw [h1, h2, Nat.add_sub_cancel]
      push_cast; ring
  have h1 : ∀ m, ∫⁻ ω, ENNReal.ofReal (Y ω ^ (2 * m) / ((2 * m).factorial : ℝ)) ∂μ ≤
      ENNReal.ofReal ((q / 2) ^ m / (m.factorial : ℝ)) := fun m => by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hi m).div_const _)
      (Eventually.of_forall fun _ => hpos _ _), integral_div]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd : (0 : ℝ) < ((2 * m - 1).doubleFactorial : ℝ) := by
      exact_mod_cast Nat.doubleFactorial_pos _
    refine (div_le_div_of_nonneg_right (hb m) (by positivity)).trans_eq ?_
    rw [hfac, div_pow]
    field_simp
  have hexp : HasSum (fun m : ℕ => (q / 2) ^ m / (m.factorial : ℝ)) (Real.exp (q / 2)) := by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (q / 2)
    rwa [← Real.exp_eq_exp_ℝ] at this
  have h2 : ∫⁻ ω, ENNReal.ofReal (Real.cosh (Y ω)) ∂μ ≤ ENNReal.ofReal (Real.exp (q / 2)) := by
    calc _ = ∫⁻ ω, ∑' m : ℕ, ENNReal.ofReal (Y ω ^ (2 * m) / ((2 * m).factorial : ℝ)) ∂μ := by
          refine lintegral_congr fun ω => ?_
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => hpos m _) (Real.hasSum_cosh _).summable,
            (Real.hasSum_cosh _).tsum_eq]
      _ = ∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal (Y ω ^ (2 * m) / ((2 * m).factorial : ℝ)) ∂μ :=
          lintegral_tsum fun m => ((hY.pow_const _).div_const _).ennreal_ofReal.aemeasurable
      _ ≤ ∑' m : ℕ, ENNReal.ofReal ((q / 2) ^ m / (m.factorial : ℝ)) := tsum_le_tsum h1
      _ = _ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hexp.summable, hexp.tsum_eq]
  have h3 : Integrable (fun ω => Real.cosh (Y ω)) μ :=
    ⟨(Real.continuous_cosh.measurable.comp hY).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.cosh_pos _).le)).mpr
        (h2.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨h3, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h3
    (Eventually.of_forall fun _ => (Real.cosh_pos _).le)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h2

/-! ## The limit field -/

section Limit

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)}

/-- **Every limit field is a random tempered distribution.** -/
theorem IsFieldLimit.exists_temperedVersion (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop) :
    ∃ T, IsTemperedVersion (μ : Measure (Test 3 → ℝ)) T := by
  obtain ⟨K, hK, hb⟩ := exists_second_moment_le
  have hg : GlobalSecondMoment K (μ : Measure (Test 3 → ℝ)) :=
    { linear := h.ae_linear hφ
      memLp := fun f => by simpa using h.memLp_prod hφ (k := 1) fun _ => f
      bound := hb h hφ }
  obtain ⟨T, h1, h2⟩ := hg.exists_tempered hK.le
  exact ⟨T, h1, h2⟩

/-- **Exponential moments of the tempered limit field**, with a constant `K` common to all limit
fields: `𝔼 cosh(T f) ≤ exp((∫ f² + K (∫ |f|)²) / 2)`. -/
theorem exists_tempered_cosh_le : ∃ K : ℝ, 0 < K ∧
    ∀ {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)}, IsFieldLimit φ μ →
      Tendsto φ atTop atTop → ∀ T, IsTemperedVersion (μ : Measure (Test 3 → ℝ)) T →
      ∀ f : 𝓢(Fin 3 → ℝ, ℝ),
        Integrable (fun X => Real.cosh (T X f)) (μ : Measure (Test 3 → ℝ)) ∧
          ∫ X, Real.cosh (T X f) ∂(μ : Measure (Test 3 → ℝ)) ≤ Real.exp (testSize K f / 2) := by
  obtain ⟨K, hK, hb⟩ := exists_even_moment_le
  refine ⟨K, hK, fun {φ μ} h hφ T hT f => ?_⟩
  have key : ∀ m, _ := fun m => hT.even_moment hK.le m
    (c := ((2 * m - 1).doubleFactorial : ℝ)) (by positivity)
    (fun g => by simpa using h.integrable_prod two_lt_three hφ (k := 2 * m) fun _ => g)
    (fun g => hb h hφ g m) f
  exact integral_cosh_le_of_even_moments (hT.measurable f) (testSize_nonneg hK.le _)
    (fun m => (key m).1) fun m => (key m).2

end Limit

end StatMech.Ising.Scaling.Field
