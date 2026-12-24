/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldGlobalBound
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RandomFunctional
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SchwartzKernel

/-!
# The Limit Field as a Random Tempered Distribution

Let `μ` be the law of a field `X` indexed by the continuous compactly supported tests on `ℝ^d`,
linear in the test up to null sets, with `𝔼[(X f)²] ≤ ∫ f² + K (∫ |f|)²` (`GlobalSecondMoment`).
Then there is **one** map `T` from the sample space to the tempered distributions `𝓢(ℝ^d) → ℝ`,
with `T X f = X f` almost surely for every compactly supported Schwartz function `f`
(`GlobalSecondMoment.exists_tempered`). The null sets of the linearity of `X` depend on the tests;
here every `T X` is linear and continuous.

With `ρ x = (1 + |x|²)^(d + 1)`, the field `F ↦ X (F / ρ)` is bounded from `L²(ℝ^d)` to `L²(μ)`.
The function `ρ f` is given by the square integrable kernel of `SchwartzKernel`, so
`exists_randomVector` applies.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology Finset SchwartzMap
open scoped CompactlySupported InnerProductSpace ENNReal
open StatMech.RandomFunctional StatMech.SchwartzKernel

variable {d : ℕ}

/-! ## Weighted tests -/

/-- The weight `(1 + |x|²)^(d + 1)` on `ℝ^d`, with the Euclidean norm. -/
noncomputable def weight (x : Fin d → ℝ) : ℝ :=
  wt (EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 x)

lemma weight_pos (x : Fin d → ℝ) : 0 < weight x := wt_pos _

lemma one_le_weight (x : Fin d → ℝ) : 1 ≤ weight x := one_le_wt _

lemma continuous_weight : Continuous (weight (d := d)) :=
  continuous_wt.comp (PiLp.continuous_toLp 2 _)

lemma memLp_inv_weight : MemLp (fun x : Fin d → ℝ => (weight x)⁻¹) 2 :=
  memLp_inv_wt.comp_measurePreserving (PiLp.volume_preserving_toLp (Fin d))

/-- The test `F / weight`. -/
noncomputable def damp (F : Test d) : Test d where
  toFun x := (weight x)⁻¹ * F x
  continuous_toFun := (continuous_weight.inv₀ fun x => (weight_pos x).ne').mul F.continuous
  hasCompactSupport' := F.hasCompactSupport.mul_left

lemma damp_apply (F : Test d) (x : Fin d → ℝ) : damp F x = (weight x)⁻¹ * F x := rfl

lemma damp_smul_add (r : ℝ) (F G : Test d) : damp (r • F + G) = r • damp F + damp G := by
  ext x
  change (weight x)⁻¹ * (r * F x + G x) = r * ((weight x)⁻¹ * F x) + (weight x)⁻¹ * G x
  ring

lemma memLp_test (f : Test d) (p : ℝ≥0∞) : MemLp f p (volume : Measure (Fin d → ℝ)) :=
  f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

/-- The tests in `L²`. -/
noncomputable def testL2 : Test d →ₗ[ℝ] Lp ℝ 2 (volume : Measure (Fin d → ℝ)) where
  toFun f := (memLp_test f 2).toLp _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma denseRange_testL2 : DenseRange (testL2 (d := d)) := by
  intro F
  refine EMetric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨g, hg, hle, hgc, hgm⟩ :=
    (Lp.memLp F).exists_hasCompactSupport_eLpNorm_sub_le (by simp) hδ.ne'
  refine ⟨_, ⟨⟨⟨g, hgc⟩, hg⟩, rfl⟩, ?_⟩
  rw [Lp.edist_def]
  refine lt_of_le_of_lt (le_of_eq_of_le (eLpNorm_congr_ae ?_) hle) hδε
  exact (EventuallyEq.refl _ _).sub (hgm.coeFn_toLp)

/-! ## The construction -/

/-- What the construction uses: the field is linear, and its second moment is bounded by
`L¹` and `L²` norms over all of space. -/
structure GlobalSecondMoment (K : ℝ) (μ : Measure (Test d → ℝ)) : Prop where
  /-- Linearity in the test. -/
  linear : ∀ (a : ℝ) (f g : Test d), ∀ᵐ X ∂μ, X (a • f + g) = a * X f + X g
  /-- Square integrability. -/
  memLp : ∀ f : Test d, MemLp (fun X : Test d → ℝ => X f) 2 μ
  /-- The bound. -/
  bound : ∀ f : Test d, ∫ X, X f ^ 2 ∂μ ≤ (∫ y, f y ^ 2) + K * (∫ y, |f y|) ^ 2

variable {K : ℝ} {μ : Measure (Test d → ℝ)}

lemma sq_integral_damp_le (F : Test d) : (∫ y, |damp F y|) ^ 2 ≤
    (∫ y : Fin d → ℝ, (weight y)⁻¹ ^ 2) * ∫ y, F y ^ 2 := by
  have hF : MemLp (fun y => |F y|) 2 (volume : Measure (Fin d → ℝ)) := (memLp_test F 2).abs
  have h1 := abs_real_inner_le_norm (memLp_inv_weight.toLp _) (hF.toLp _)
  have h2 : ⟪memLp_inv_weight.toLp _, hF.toLp _⟫_ℝ = ∫ y, |damp F y| := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [memLp_inv_weight.coeFn_toLp, hF.coeFn_toLp] with y h3 h4
    rw [h3, h4, damp_apply, abs_mul, abs_of_pos (inv_pos.mpr (weight_pos y))]
    exact mul_comm _ _
  have h3 : ‖memLp_inv_weight.toLp (fun x : Fin d → ℝ => (weight x)⁻¹)‖ ^ 2 =
      ∫ y : Fin d → ℝ, (weight y)⁻¹ ^ 2 := by
    rw [sq_norm_eq_integral]
    exact integral_congr_ae (memLp_inv_weight.coeFn_toLp.mono fun y hy => by simp only [hy])
  have h4 : ‖hF.toLp _‖ ^ 2 = ∫ y, F y ^ 2 := by
    rw [sq_norm_eq_integral]
    exact integral_congr_ae (hF.coeFn_toLp.mono fun y hy => by simp only [hy, sq_abs])
  rw [h2] at h1
  rw [← h3, ← h4, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- The size of `F / weight` in the second moment bound. -/
lemma size_damp_le (hK : 0 ≤ K) (F : Test d) : (∫ y, damp F y ^ 2) + K * (∫ y, |damp F y|) ^ 2 ≤
    (1 + K * ∫ y : Fin d → ℝ, (weight y)⁻¹ ^ 2) * ∫ y, F y ^ 2 := by
  have h3 : ∫ y, damp F y ^ 2 ≤ ∫ y, F y ^ 2 := by
    refine integral_mono (memLp_test (damp F) 2).integrable_sq (memLp_test F 2).integrable_sq
      fun y => ?_
    beta_reduce
    rw [damp_apply, mul_pow]
    refine mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (inv_pos.mpr (weight_pos y)).le
      (inv_le_one_of_one_le₀ (one_le_weight y)))
  have h4 := mul_le_mul_of_nonneg_left (sq_integral_damp_le F) hK
  linarith

lemma sq_norm_testL2 (F : Test d) : ‖testL2 F‖ ^ 2 = ∫ y, F y ^ 2 := by
  rw [sq_norm_eq_integral]
  exact integral_congr_ae ((memLp_test F 2).coeFn_toLp.mono fun X hX => by
    beta_reduce; exact congrArg (· ^ 2) hX)

/-- `F ↦ X (F / weight)`, as a linear map into `L²(μ)`. -/
noncomputable def dampedField (h : GlobalSecondMoment K μ) : Test d →ₗ[ℝ] Lp ℝ 2 μ where
  toFun F := (h.memLp (damp F)).toLp _
  map_add' F G := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [h.linear 1 (damp F) (damp G)] with X hX
    have := damp_smul_add 1 F G
    rw [one_smul] at this
    rw [this, hX, one_mul]; rfl
  map_smul' r F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [h.linear r (damp F) (damp 0), h.linear 1 (damp 0) (damp 0)] with X h1 h2
    have e := damp_smul_add r F 0
    have e0 := damp_smul_add 1 (0 : Test d) 0
    rw [add_zero] at e
    rw [smul_zero, zero_add] at e0
    rw [← e0] at h2
    rw [e, h1, show X (damp 0) = 0 by linarith, add_zero]; rfl

lemma norm_dampedField_le (h : GlobalSecondMoment K μ) (hK : 0 ≤ K) (F : Test d) :
    ‖dampedField h F‖ ≤ √(1 + K * ∫ y : Fin d → ℝ, (weight y)⁻¹ ^ 2) * ‖testL2 F‖ := by
  have hI : 0 ≤ ∫ y : Fin d → ℝ, (weight y)⁻¹ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h1 : ‖dampedField h F‖ ^ 2 = ∫ X, X (damp F) ^ 2 ∂μ := by
    rw [sq_norm_eq_integral]
    exact integral_congr_ae ((h.memLp (damp F)).coeFn_toLp.mono fun X hX => by
      beta_reduce; exact congrArg (· ^ 2) hX)
  rw [h1, sq_norm_testL2]
  exact (h.bound (damp F)).trans (size_damp_le hK F)

/-- A Schwartz function on `ℝ^d` seen on the Euclidean space. -/
noncomputable def toEuclidean : 𝓢(Fin d → ℝ, ℝ) →L[ℝ] 𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  compCLMOfContinuousLinearEquiv ℝ (EuclideanSpace.equiv (Fin d) ℝ)

/-- The kernel of `SchwartzKernel`, on `ℝ^d`. -/
noncomputable def kernelPi (x : Fin d → ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := kernel (WithLp.toLp 2 x)

lemma inner_kernelPi (f : 𝓢(Fin d → ℝ, ℝ)) (x : Fin d → ℝ) :
    ⟪kernelPi x, jmap (toEuclidean f)⟫_ℝ = weight x * f x :=
  inner_kernel_jmap (toEuclidean f) (WithLp.toLp 2 x)

/-- The kernel is square integrable. -/
lemma memLp_kernelPi : MemLp (fun x : Fin d → ℝ => ‖kernelPi x‖) 2 :=
  memLp_kernel.comp_measurePreserving (PiLp.volume_preserving_toLp (Fin d))

lemma aestronglyMeasurable_kernelPi (k : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable (fun x : Fin d → ℝ => ⟪kernelPi x, k⟫_ℝ) volume :=
  (aestronglyMeasurable_kernel k).comp_measurePreserving (PiLp.volume_preserving_toLp (Fin d))

/-- The field on `L²(ℝ^d)`: the extension of `F ↦ X (F / weight)`. -/
noncomputable def dampedOp (h : GlobalSecondMoment K μ) :
    Lp ℝ 2 (volume : Measure (Fin d → ℝ)) →L[ℝ] Lp ℝ 2 μ := (dampedField h).extendOfNorm testL2

lemma dampedOp_testL2 (h : GlobalSecondMoment K μ) (hK : 0 ≤ K) (F : Test d) :
    dampedOp h (testL2 F) = dampedField h F :=
  LinearMap.extendOfNorm_eq denseRange_testL2 ⟨_, norm_dampedField_le h hK⟩ F

/-- **The field through one random vector**: there is a random vector `a` in a Hilbert space with
`⟪a X, J f⟫ = X f` almost surely for every Schwartz function `f` with compact support. -/
theorem GlobalSecondMoment.exists_vector (h : GlobalSecondMoment K μ) (hK : 0 ≤ K) :
    ∃ a : (Test d → ℝ) → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ k, Measurable fun X => ⟪a X, k⟫_ℝ) ∧
      (∀ k, (fun X => ⟪a X, k⟫_ℝ) =ᵐ[μ]
        dampedOp h (kernelOp kernelPi aestronglyMeasurable_kernelPi memLp_kernelPi k)) ∧
      ∀ (f : 𝓢(Fin d → ℝ, ℝ)) (g : Test d), (∀ x, f x = g x) →
        ∀ᵐ X ∂μ, ⟪a X, jmap (toEuclidean f)⟫_ℝ = X g := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨a, ham, ha⟩ := exists_randomVector aestronglyMeasurable_kernelPi
    (memLp_kernelPi (d := d)) (dampedOp h)
  refine ⟨a, ham, ha, fun f g hfg => ?_⟩
  -- the weighted test
  let F : Test d := ⟨⟨fun x => weight x * g x, continuous_weight.mul g.continuous⟩,
    g.hasCompactSupport.mul_left⟩
  have hF : damp F = g := by
    ext x
    change (weight x)⁻¹ * (weight x * g x) = g x
    rw [inv_mul_cancel_left₀ (weight_pos x).ne']
  have e1 : kernelOp kernelPi aestronglyMeasurable_kernelPi memLp_kernelPi
      (jmap (toEuclidean f)) = testL2 F := by
    refine Lp.ext ((coeFn_kernelOp _ _ _).trans ?_)
    refine EventuallyEq.trans (Eventually.of_forall fun x => ?_) (memLp_test F 2).coeFn_toLp.symm
    beta_reduce
    rw [inner_kernelPi, hfg]; rfl
  have h1 := ha (jmap (toEuclidean f))
  rw [e1, dampedOp_testL2 h hK] at h1
  filter_upwards [h1, (h.memLp (damp F)).coeFn_toLp] with X h2 h3
  refine h2.trans (h3.trans ?_)
  rw [hF]

/-- **The field is a random tempered distribution.** There is one map `T` from the sample space to
the tempered distributions, measurable in the sense that every `T · f` is measurable, such that
`T X f = X f` almost surely for every Schwartz function `f` with compact support. -/
theorem GlobalSecondMoment.exists_tempered (h : GlobalSecondMoment K μ) (hK : 0 ≤ K) :
    ∃ T : (Test d → ℝ) → 𝓢(Fin d → ℝ, ℝ) →L[ℝ] ℝ, (∀ f, Measurable fun X => T X f) ∧
      ∀ (f : 𝓢(Fin d → ℝ, ℝ)) (g : Test d), (∀ x, f x = g x) → ∀ᵐ X ∂μ, T X f = X g := by
  obtain ⟨a, ham, -, ha⟩ := h.exists_vector hK
  exact ⟨fun X => (innerSL ℝ (a X)).comp (jmap.comp toEuclidean), fun f => ham _, ha⟩

end StatMech.Ising.Scaling.Field
