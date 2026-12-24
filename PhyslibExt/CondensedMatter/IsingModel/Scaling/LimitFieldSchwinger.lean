/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldTemperedOS
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ProductPairing
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RandomVectorMoments
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SchwartzTensor

/-!
# The `k`-Point Functions of the Limit Field as Tempered Distributions

For a limit field `T` of the critical 3D Ising model the `k`-point function is defined on products
of tests, `(f₁, …, f_k) ↦ 𝔼 ∏ i, T f_i`. `limitField_schwinger` proves that it is the restriction to
products of **one** continuous linear functional `S k` on the Schwartz space of `(ℝ³)^k`, with the
growth bound

  `|S k F| ≤ α (k!)^26 |F|_{24 k}`,

where `|F|_p` is the Schwartz norm of order `p` and `α` is common to all `k` and to all limit
fields. This is the linear growth condition (E0') of K. Osterwalder and R. Schrader, *Axioms for
Euclidean Green's functions II*, with `schwartzNorm` (operator norms of the derivatives, and the
largest coordinate for the size of `x`) as the Schwartz norm. The exponents are not optimal.

The proof does not use a kernel theorem. The field is `T f = ⟪a, J f⟫` for one random vector `a`
(`GlobalSecondMoment.exists_vector`) whose moments are those of a Gaussian vector up to constants
(`exists_moment_le`), and `S k F` is the expectation of `prodPairing F` at `(a, …, a)`.

## What is not covered

* Uniqueness of `S k` (the density of products in the Schwartz space of `(ℝ³)^k`).
* Euclidean invariance, reflection positivity, symmetry and clustering are proved for products of
  tests (`TemperedOSProperties`), and are not restated for joint test functions.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology Finset SchwartzMap
open scoped CompactlySupported InnerProductSpace ENNReal
open StatMech.RandomFunctional StatMech.SchwartzKernel StatMech.Ising.Scaling.AngularInduction

variable {d : ℕ} {K : ℝ} {μ : Measure (Test d → ℝ)}

/-! ## Moments of the field on `L²` -/

/-- The constant `1 + K ∫ weight⁻²`. -/
noncomputable def dampConst (d : ℕ) (K : ℝ) : ℝ := 1 + K * ∫ y : Fin d → ℝ, (weight y)⁻¹ ^ 2

lemma dampConst_pos (d : ℕ) (hK : 0 ≤ K) : 0 < dampConst d K :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg hK (integral_nonneg fun _ => sq_nonneg _))

/-- Even moments pass from the tests to `L²(ℝ^d)`. -/
lemma dampedOp_moment (h : GlobalSecondMoment K μ) (hK : 0 ≤ K) {m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hi : ∀ g : Test d, Integrable (fun X : Test d → ℝ => X g ^ (2 * m)) μ)
    (hb : ∀ g : Test d, ∫ X, X g ^ (2 * m) ∂μ ≤ c * testSize K g ^ m)
    (F : Lp ℝ 2 (volume : Measure (Fin d → ℝ))) :
    Integrable (fun X => dampedOp h F X ^ (2 * m)) μ ∧
      ∫ X, dampedOp h F X ^ (2 * m) ∂μ ≤ c * (dampConst d K * ‖F‖ ^ 2) ^ m := by
  have hC := (dampConst_pos d hK).le
  have hpos : ∀ t : ℝ, 0 ≤ t ^ (2 * m) := fun t => by rw [pow_mul]; positivity
  -- approximation by tests
  obtain ⟨y, hy, hyF⟩ := mem_closure_iff_seq_limit.mp (denseRange_testL2 (d := d) F)
  choose g hg using hy
  have h1 : Tendsto (fun n => dampedOp h (testL2 (g n))) atTop (𝓝 (dampedOp h F)) := by
    simp only [hg]
    exact ((dampedOp h).continuous.tendsto F).comp hyF
  obtain ⟨θ, hθ, h2⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have h3 : ∀ᵐ X ∂μ, ∀ n, dampedOp h (testL2 (g (θ n))) X = X (damp (g (θ n))) :=
    ae_all_iff.mpr fun n => by
      rw [dampedOp_testL2 h hK]
      exact (h.memLp (damp (g (θ n)))).coeFn_toLp
  have h4 : ∀ n, ∫⁻ X, ENNReal.ofReal (X (damp (g n)) ^ (2 * m)) ∂μ ≤
      ENNReal.ofReal (c * (dampConst d K * ‖testL2 (g n)‖ ^ 2) ^ m) := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (Eventually.of_forall fun _ => hpos _)]
    refine ENNReal.ofReal_le_ofReal ((hb _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (testSize_nonneg hK _) ?_ m) hc))
    rw [sq_norm_testL2]
    exact size_damp_le hK (g n)
  have h5 : Tendsto (fun n => ENNReal.ofReal (c * (dampConst d K * ‖testL2 (g (θ n))‖ ^ 2) ^ m))
      atTop (𝓝 (ENNReal.ofReal (c * (dampConst d K * ‖F‖ ^ 2) ^ m))) := by
    simp only [hg]
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((((hyF.comp hθ.tendsto_atTop).norm.pow 2).const_mul _).pow m |>.const_mul c)
  have h6 : ∫⁻ X, ENNReal.ofReal (dampedOp h F X ^ (2 * m)) ∂μ ≤
      ENNReal.ofReal (c * (dampConst d K * ‖F‖ ^ 2) ^ m) := by
    calc _ = ∫⁻ X, liminf (fun n => ENNReal.ofReal (X (damp (g (θ n))) ^ (2 * m))) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [h2, h3] with X h7 h8
          simp only [h8] at h7
          exact ((ENNReal.continuous_ofReal.tendsto _).comp (h7.pow (2 * m))).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ X, ENNReal.ofReal (X (damp (g (θ n))) ^ (2 * m)) ∂μ) atTop :=
          lintegral_liminf_le fun n => ((measurable_pi_apply _).pow_const _).ennreal_ofReal
      _ ≤ liminf (fun n => ENNReal.ofReal (c * (dampConst d K * ‖testL2 (g (θ n))‖ ^ 2) ^ m))
          atTop := liminf_le_liminf (Eventually.of_forall fun n => h4 (θ n))
      _ = _ := h5.liminf_eq
  have h7 : Integrable (fun X => dampedOp h F X ^ (2 * m)) μ :=
    ⟨((Lp.aestronglyMeasurable _).pow _),
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => hpos _)).mpr
        (h6.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨h7, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h7 (Eventually.of_forall fun _ => hpos _)] at h6
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h6

lemma doubleFactorial_le (k : ℕ) : ((2 * k - 1).doubleFactorial : ℝ) ≤ 2 ^ k * k.factorial := by
  have h : (2 * k - 1).doubleFactorial ≤ 2 ^ k * k.factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_one,
        Nat.factorial_succ, pow_succ]
      calc _ ≤ (2 * (k + 1)) * (2 ^ k * k.factorial) := Nat.mul_le_mul (by omega) ih
        _ = _ := by ring
  exact_mod_cast h

/-! ## The functional -/

section Functional

variable {k : ℕ} [IsProbabilityMeasure μ]
  {a : (Test d → ℝ) → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}

/-- `prodPairing F` at `(a X, …, a X)`: the tensor power `T ⊗ ⋯ ⊗ T` applied to `F`. -/
noncomputable def tensorPower
    (a : (Test d → ℝ) → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) (X : Test d → ℝ) : ℂ :=
  prodPairing F fun _ => density (a X)

lemma norm_tensorPower_le (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) (X : Test d → ℝ) :
    ‖tensorPower a F X‖ ≤ growthConst d k * schwartzNorm (6 * (d + 1) * k) F *
      (‖density (d := d)‖ ^ k * ‖a X‖ ^ k) := by
  refine (norm_prodPairing_le F _).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (growthConst_nonneg d k) (schwartzNorm_nonneg _ _)))
  rw [prod_const, card_univ, Fintype.card_fin, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (density.le_opNorm _) k

lemma pow_le_one_add_sq (t : ℝ) (k : ℕ) : t ^ k ≤ 1 + t ^ (2 * k) := by
  rw [mul_comm 2, pow_mul]
  nlinarith [sq_nonneg (t ^ k - 1)]

lemma integrable_tensorPower (ha : StronglyMeasurable a)
    (hi : Integrable (fun X => ‖a X‖ ^ (2 * k)) μ) (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) :
    Integrable (tensorPower a F) μ := by
  have hc : Continuous fun v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) =>
      prodPairing F fun _ : Fin k => density v :=
    (prodPairing F).cont.comp (continuous_pi fun _ => density.continuous)
  refine (((integrable_const (1 : ℝ)).add hi).const_mul (growthConst d k *
    schwartzNorm (6 * (d + 1) * k) F * ‖density (d := d)‖ ^ k)).mono'
    (hc.comp_stronglyMeasurable ha).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
  refine (norm_tensorPower_le F X).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_one_add_sq _ k) (mul_nonneg
    (mul_nonneg (growthConst_nonneg d k) (schwartzNorm_nonneg _ _)) (by positivity))

lemma norm_integral_tensorPower_le (hi : Integrable (fun X => ‖a X‖ ^ (2 * k)) μ) {B : ℝ}
    (hB : ∫ X, ‖a X‖ ^ (2 * k) ∂μ ≤ B) (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) :
    ‖∫ X, tensorPower a F X ∂μ‖ ≤ growthConst d k * ‖density (d := d)‖ ^ k * (1 + B) *
      schwartzNorm (6 * (d + 1) * k) F := by
  have h0 : 0 ≤ growthConst d k * schwartzNorm (6 * (d + 1) * k) F * ‖density (d := d)‖ ^ k :=
    mul_nonneg (mul_nonneg (growthConst_nonneg d k) (schwartzNorm_nonneg _ _)) (by positivity)
  refine (norm_integral_le_of_norm_le (((integrable_const (1 : ℝ)).add hi).const_mul
    (growthConst d k * schwartzNorm (6 * (d + 1) * k) F * ‖density (d := d)‖ ^ k))
    (Eventually.of_forall fun X => (norm_tensorPower_le F X).trans ?_)).trans ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_one_add_sq _ k) h0
  · rw [integral_const_mul]
    have e : ∫ X, ((fun _ => (1 : ℝ)) + fun X => ‖a X‖ ^ (2 * k) : (Test d → ℝ) → ℝ) X ∂μ =
        1 + ∫ X, ‖a X‖ ^ (2 * k) ∂μ := by
      rw [integral_add' (integrable_const _) hi]; simp
    rw [e]
    refine (mul_le_mul_of_nonneg_left (add_le_add_right hB 1) h0).trans_eq ?_
    ring

/-- The `k`-point functional `F ↦ 𝔼 (T ⊗ ⋯ ⊗ T) F`. -/
noncomputable def schwingerCLM (ha : StronglyMeasurable a)
    (hi : Integrable (fun X => ‖a X‖ ^ (2 * k)) μ) : 𝓢(Fin k → Fin d → ℝ, ℝ) →L[ℝ] ℝ :=
  mkCLMtoNormedSpace (fun F => (∫ X, tensorPower a F X ∂μ).re)
    (fun F G => by
      rw [← Complex.add_re, ← integral_add (integrable_tensorPower ha hi F)
        (integrable_tensorPower ha hi G)]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun X => prodPairing_add F G _))
    (fun r F => by
      have : ∫ X, tensorPower a (r • F) X ∂μ = r * ∫ X, tensorPower a F X ∂μ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun X => prodPairing_smul r F _)
      rw [this, Complex.re_ofReal_mul]; rfl)
    ⟨Finset.Iic (6 * (d + 1) * k, 6 * (d + 1) * k),
      growthConst d k * ‖density (d := d)‖ ^ k * (1 + ∫ X, ‖a X‖ ^ (2 * k) ∂μ),
      mul_nonneg (mul_nonneg (growthConst_nonneg d k) (by positivity))
        (add_nonneg zero_le_one (integral_nonneg fun _ => by positivity)),
      fun F => (Complex.abs_re_le_norm _).trans (norm_integral_tensorPower_le hi le_rfl F)⟩

lemma schwingerCLM_apply (ha : StronglyMeasurable a)
    (hi : Integrable (fun X => ‖a X‖ ^ (2 * k)) μ) (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) :
    schwingerCLM ha hi F = (∫ X, tensorPower a F X ∂μ).re := rfl

omit [IsProbabilityMeasure μ] in
/-- The tensor power on a product of tests. -/
lemma tensorPower_prod {F : 𝓢(Fin k → Fin d → ℝ, ℝ)} {f : Fin k → 𝓢(Fin d → ℝ, ℝ)}
    (hF : ∀ x, F x = ∏ i, f i (x i)) (X : Test d → ℝ) :
    tensorPower a F X = ((∏ i, ⟪a X, jmap (toEuclidean (f i))⟫_ℝ : ℝ) : ℂ) := by
  rw [tensorPower, prodPairing_prod hF, Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  exact integral_density_mul (a X) (toEuclidean (f i))

end Functional

/-! ## The limit field -/

/-- **The `k`-point functions of every limit field are tempered distributions of linear growth.**
There is one constant `α` such that for every limit field of the critical 3D Ising model, and every
version `T` of it as a random tempered distribution, there are continuous linear functionals `S k`
on the Schwartz space of `(ℝ³)^k` with `S k (tensorS f) = 𝔼 ∏ i, T f_i` and
`|S k F| ≤ α (k!)^26 |F|_{24 k}`. -/
theorem limitField_schwinger : ∃ α : ℝ, 0 < α ∧
    ∀ {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)}, IsFieldLimit φ μ →
      Tendsto φ atTop atTop → ∀ T, IsTemperedVersion (μ : Measure (Test 3 → ℝ)) T →
      ∃ S : ∀ k : ℕ, 𝓢(Fin k → Fin 3 → ℝ, ℝ) →L[ℝ] ℝ,
        (∀ (k : ℕ) (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)),
          S k (tensorS f) = ∫ X, ∏ i, T X (f i) ∂(μ : Measure (Test 3 → ℝ))) ∧
        ∀ (k : ℕ) (F : 𝓢(Fin k → Fin 3 → ℝ, ℝ)),
          |S k F| ≤ α * (k.factorial : ℝ) ^ 26 * schwartzNorm (24 * k) F := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨K, hK, hb⟩ := exists_even_moment_le
  obtain ⟨q, hq, hmom⟩ := exists_moment_le (Ω := Test 3 → ℝ)
    (aestronglyMeasurable_kernelPi (d := 3)) memLp_kernelPi
  obtain ⟨A, hA, hgrow⟩ := growthConst_le 3
  set Q := dampConst 3 K * q with hQ
  have hC := dampConst_pos 3 hK.le
  have hQ0 : 0 ≤ Q := mul_nonneg hC.le hq
  set D := ‖density (d := 3)‖ + 1 with hD
  have hD0 : 1 ≤ D := le_add_of_nonneg_left (norm_nonneg _)
  set c₀ := 2 * A * D * (1 + Q) with hc₀
  have hc0 : 0 < c₀ := by positivity
  refine ⟨c₀ * Real.exp c₀, by positivity, fun {φ μ} h hφ T hT => ?_⟩
  have hg : GlobalSecondMoment K (μ : Measure (Test 3 → ℝ)) :=
    { linear := h.ae_linear hφ
      memLp := fun f => by simpa using h.memLp_prod hφ (k := 1) fun _ => f
      bound := fun f => by simpa using hb h hφ f 1 }
  obtain ⟨a, ham, ha, hav⟩ := hg.exists_vector hK.le
  obtain ⟨hasm, hmom'⟩ := hmom (dampedOp hg) ham ha
  have key : ∀ m : ℕ, _ := fun m => hmom' (m := m) (c := ((2 * m - 1).doubleFactorial : ℝ)) hC
    (by exact_mod_cast Nat.doubleFactorial_pos _)
    (dampedOp_moment hg hK.le (by positivity)
      (fun g => by simpa using h.integrable_prod two_lt_three hφ (k := 2 * m) fun _ => g)
      fun g => hb h hφ g m)
  refine ⟨fun k => schwingerCLM hasm (key k).1, fun k f => ?_, fun k F => ?_⟩
  · -- products
    have hT' : IsTemperedVersion (μ : Measure (Test 3 → ℝ))
        fun X => (innerSL ℝ (a X)).comp (jmap.comp toEuclidean) := ⟨fun f => ham _, hav⟩
    rw [schwingerCLM_apply]
    simp only [tensorPower_prod (tensorS_apply f)]
    rw [integral_complex_ofReal, Complex.ofReal_re]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr fun i => hT'.unique hT (f i)] with X hX
    exact prod_congr rfl fun i _ => hX i
  · -- the growth bound
    have hk := norm_integral_tensorPower_le (key k).1 (key k).2 F
    refine (Complex.abs_re_le_norm _).trans (hk.trans (mul_le_mul_of_nonneg_right ?_
      (schwartzNorm_nonneg _ _)))
    have hfac : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
    have h1 : 1 + ((2 * k - 1).doubleFactorial : ℝ) * Q ^ k ≤
        2 ^ (k + 1) * k.factorial * (1 + Q) ^ k := by
      have b1 := doubleFactorial_le k
      have b2 : Q ^ k ≤ (1 + Q) ^ k := pow_le_pow_left₀ hQ0 (by linarith) k
      have b3 : (1 : ℝ) ≤ (1 + Q) ^ k := one_le_pow₀ (by linarith)
      have b4 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
      have b5 : (1 : ℝ) ≤ 2 ^ k * k.factorial * (1 + Q) ^ k :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le b4 hfac) b3
      have b6 : ((2 * k - 1).doubleFactorial : ℝ) * Q ^ k ≤
          2 ^ k * k.factorial * (1 + Q) ^ k :=
        mul_le_mul b1 b2 (by positivity) (by positivity)
      rw [pow_succ]; linarith
    have h2 : ‖density (d := 3)‖ ^ k ≤ D ^ (k + 1) :=
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith) k).trans
        (pow_le_pow_right₀ hD0 (Nat.le_succ k))
    have h3 : (1 + Q) ^ k ≤ (1 + Q) ^ (k + 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_succ k)
    have h4 : c₀ ^ k ≤ Real.exp c₀ * k.factorial := by
      have := Real.pow_div_factorial_le_exp c₀ hc0.le k
      rwa [div_le_iff₀ (by positivity)] at this
    calc _ ≤ A ^ (k + 1) * (k.factorial : ℝ) ^ 24 * D ^ (k + 1) *
          (2 ^ (k + 1) * k.factorial * (1 + Q) ^ (k + 1)) := by
          refine mul_le_mul (mul_le_mul (hgrow k) h2 (by positivity) (by positivity))
            (h1.trans ?_) (by positivity) (by positivity)
          gcongr
      _ = c₀ * c₀ ^ k * (k.factorial : ℝ) ^ 25 := by
          rw [← pow_succ', hc₀]; simp only [mul_pow]; ring
      _ ≤ c₀ * (Real.exp c₀ * k.factorial) * (k.factorial : ℝ) ^ 25 := by gcongr
      _ = _ := by ring

end StatMech.Ising.Scaling.Field
