/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhaselessSphereRegularity3D

/-!
# Conservation of the energy flux off the ball (3D)

For `v = helmholtzVolumeRaw k η u` with `X ⊆ closedBall 0 R` and a real `C¹` function `h` with
compact support in `{a ≤ ‖x‖}`, `a > R`:

`Im ∫ conj v · ⟨∇v, ∇h⟩ = 0` (`im_integral_flux_eq_zero`).

Proof: integrate by parts in each coordinate. The derivative of `conj v · ∂_j v` is
`|∂_j v|² + conj v · ∂_j ∂_j v`, and `Σ_j ∂_j ∂_j v = -k² v` off the ball, so the sum is real.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhaselessSphere3D

open MeasureTheory Filter Topology Metric Set ContinuousLinearMap
open scoped RealInnerProductSpace ComplexConjugate
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

/-- A function vanishing off a compact `K`, measurable and bounded on `K`, is integrable. -/
theorem integrable_of_compact_bound {E : Type*} [NormedAddCommGroup E] {F : R3 → E} {K : Set R3} (hK : IsCompact K)
    (hF : ∀ x, x ∉ K → F x = 0) (hm : AEStronglyMeasurable F ((volume : Measure R3).restrict K))
    {C : ℝ} (hC : ∀ x ∈ K, ‖F x‖ ≤ C) : Integrable F := by
  have hEq : F = K.indicator F := funext fun x => by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hF x hx]
  rw [hEq, integrable_indicator_iff hK.measurableSet]
  have : IsFiniteMeasure ((volume : Measure R3).restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact Integrable.of_bound hm C ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall hC))

theorem tsupport_ofReal_comp (h : R3 → ℝ) :
    tsupport (fun x => (h x : ℂ)) = tsupport h := by
  unfold tsupport
  congr 1
  ext x
  simp [Function.mem_support]

/-- **Flux identity.** `Im ∫ Σ_j conj v · ∂_j v · ∂_j h = 0` for `h` real, `C¹`, with compact
support in `{a ≤ ‖x‖}`, `a > R`. -/
theorem im_integral_flux_eq_zero (k : ℝ) (b : OrthonormalBasis (Fin 3) ℝ R3) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {h : R3 → ℝ} (hh : ContDiff ℝ 1 h)
    (hhc : HasCompactSupport h) {a : ℝ} (ha : R < a) (hsupp : ∀ x ∈ tsupport h, a ≤ ‖x‖) :
    ∫ x, (∑ j : Fin 3, conj (helmholtzVolumeRaw k η u x) *
        fderiv ℝ (helmholtzVolumeRaw k η u) x (b j) * (fderiv ℝ h x (b j) : ℂ)).im = 0 := by
  set v := helmholtzVolumeRaw k η u with hvdef
  set K := tsupport h
  have hK : IsCompact K := hhc
  have hKE : ∀ x ∈ K, R < ‖x‖ := fun x hx => lt_of_lt_of_le ha (hsupp x hx)
  set δ : ℝ := a - R
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hKδ : ∀ x ∈ K, R + δ ≤ ‖x‖ := fun x hx => by simp only [δ]; linarith [hsupp x hx]
  have hb : ∀ j, ‖b j‖ = 1 := fun j => b.orthonormal.1 j
  -- bounds on `K`
  set A0 : ℝ := ∫ y in X, ‖(η : L2R 3) y * u y‖
  set Bv : ℝ := k ^ 2 * ((4 * Real.pi * δ)⁻¹ * A0)
  set BD : ℝ := k ^ 2 * ((4 * Real.pi * δ)⁻¹ * (|k| + δ⁻¹) * A0)
  set B2 : ℝ := k ^ 2 * ((4 * Real.pi * δ)⁻¹ * (k ^ 2 + 4 * |k| * δ⁻¹ + 4 * δ⁻¹ ^ 2) * 1 * A0)
  have hA0 : 0 ≤ A0 := integral_nonneg fun _ => norm_nonneg _
  have hBv : ∀ x ∈ K, ‖v x‖ ≤ Bv := fun x hx => norm_raw_le k hXsub η u hδ (hKδ x hx)
  have hBD : ∀ x ∈ K, ∀ j, ‖fderiv ℝ v x (b j)‖ ≤ BD := fun x hx j =>
    ((fderiv ℝ v x).le_opNorm (b j)).trans (by
      rw [hb j, mul_one]; exact norm_fderiv_raw_le k hR hXsub η u hδ (hKδ x hx))
  have hB2 : ∀ x ∈ K, ∀ j, ‖raw2 k η u (b j) x (b j)‖ ≤ B2 := fun x hx j =>
    ((raw2 k η u (b j) x).le_opNorm (b j)).trans (by
      rw [hb j, mul_one]
      have := norm_raw2_le k hXsub η u (b j) hδ (hKδ x hx)
      rwa [hb j] at this)
  obtain ⟨Bh, hBh⟩ := hK.exists_bound_of_continuousOn hh.continuous.continuousOn
  have hfd_cont : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  obtain ⟨Bh', hBh'⟩ := hK.exists_bound_of_continuousOn hfd_cont.continuousOn
  have hBh'j : ∀ x ∈ K, ∀ j, ‖fderiv ℝ h x (b j)‖ ≤ Bh' := fun x hx j =>
    ((fderiv ℝ h x).le_opNorm (b j)).trans (by rw [hb j, mul_one]; exact hBh' x hx)
  -- the real test function as a complex one
  set g : R3 → ℂ := fun x => (h x : ℂ)
  have hhd : ∀ x, HasFDerivAt h (fderiv ℝ h x) x := fun x =>
    ((hh.differentiable one_ne_zero) x).hasFDerivAt
  have hg : ∀ x, HasFDerivAt g (Complex.ofRealCLM.comp (fderiv ℝ h x)) x := fun x =>
    Complex.ofRealCLM.hasFDerivAt.comp x (hhd x)
  have hgd : ∀ x w, fderiv ℝ g x w = (fderiv ℝ h x w : ℂ) := fun x w => by
    rw [(hg x).fderiv]; rfl
  have htsg : tsupport g = K := tsupport_ofReal_comp h
  have hg0 : ∀ x, x ∉ K → g x = 0 := fun x hx => by
    simp only [g, image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero]
  have hfd0 : ∀ x, x ∉ K → fderiv ℝ h x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (f := fderiv ℝ h)
      (fun hx' => hx (tsupport_fderiv_subset ℝ hx'))
  -- the factors
  set f : Fin 3 → R3 → ℂ := fun j x => conj (v x) * fderiv ℝ v x (b j)
  set f' : Fin 3 → R3 → (R3 →L[ℝ] ℂ) := fun j x =>
    conj (v x) • raw2 k η u (b j) x +
      fderiv ℝ v x (b j) • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ v x))
  have hv : ∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x := fun x hx =>
    (hasFDerivAt_raw_exterior k hR hXsub η u (hKE x hx)).differentiableAt.hasFDerivAt
  have hf : ∀ j, ∀ x ∈ K, HasFDerivAt (f j) (f' j x) x := fun j x hx => by
    have hc : HasFDerivAt (fun y => conj (v y))
        (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ v x)) x :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (hv x hx)
    have hd := hasFDerivAt_partial_raw k hR hXsub η u (b j) (hKE x hx)
    exact hc.mul hd
  have hf'v : ∀ j x, f' j x (b j) =
      conj (v x) * raw2 k η u (b j) x (b j) + fderiv ℝ v x (b j) * conj (fderiv ℝ v x (b j)) :=
    fun j x => by
      simp only [f', add_apply, smul_apply, smul_eq_mul, coe_comp, Function.comp_apply]
      rfl
  -- continuity of `v` and its partials on `K`
  have hvc : ContinuousOn v K := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hpc : ∀ j, ContinuousOn (fun x => fderiv ℝ v x (b j)) K := fun j x hx =>
    (hasFDerivAt_partial_raw k hR hXsub η u (b j) (hKE x hx)).continuousAt.continuousWithinAt
  have hKm : MeasurableSet K := hK.measurableSet
  have hfm : ∀ j, AEStronglyMeasurable (f j) ((volume : Measure R3).restrict K) := fun j =>
    ((Complex.continuous_conj.comp_continuousOn hvc).mul (hpc j)).aestronglyMeasurable hKm
  have hgc : Continuous g := Complex.continuous_ofReal.comp hh.continuous
  have hint2 : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      Integrable fun x => fderiv ℝ (f j) x (b j) * g x := by
    intro j _
    refine integrable_of_compact_bound hK (fun x hx => by rw [hg0 x hx, mul_zero]) ?_
      (C := (Bv * B2 + BD * BD) * Bh) fun x hx => ?_
    · exact ((measurable_fderiv_apply_const ℝ (f j) (b j)).aestronglyMeasurable).mul
        hgc.aestronglyMeasurable
    · rw [(hf j x hx).fderiv, hf'v, norm_mul]
      have hgx : ‖g x‖ ≤ Bh := by
        simp only [g, Complex.norm_real]; exact hBh x hx
      refine mul_le_mul ?_ hgx (norm_nonneg _) (by positivity)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (hBv x hx) (hB2 x hx j) (norm_nonneg _) (by positivity)
      · rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (hBD x hx j) (hBD x hx j) (norm_nonneg _) (by positivity)
  -- integration by parts in each coordinate
  have hibp : ∀ j, ∫ x, f j x * fderiv ℝ g x (b j) = -∫ x, fderiv ℝ (f j) x (b j) * g x := by
    intro j
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hint2 j (Finset.mem_univ j)) ?_ ?_ ?_ ?_
    · refine integrable_of_compact_bound hK (fun x hx => by rw [hgd, hfd0 x hx]; simp) ?_
        (C := Bv * BD * Bh') fun x hx => ?_
      · refine (hfm j).mul ?_
        have : Continuous fun x => fderiv ℝ g x (b j) := by
          simp_rw [hgd]
          exact Complex.continuous_ofReal.comp ((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.comp hfd_cont)
        exact this.aestronglyMeasurable
      · rw [norm_mul, hgd, Complex.norm_real]
        simp only [f, norm_mul, Complex.norm_conj]
        exact mul_le_mul (mul_le_mul (hBv x hx) (hBD x hx j) (norm_nonneg _) (by positivity))
          (hBh'j x hx j) (norm_nonneg _) (by positivity)
    · refine integrable_of_compact_bound hK (fun x hx => by rw [hg0 x hx, mul_zero]) ?_
        (C := Bv * BD * Bh) fun x hx => ?_
      · exact (hfm j).mul hgc.aestronglyMeasurable.restrict
      · simp only [f, g, norm_mul, Complex.norm_conj, Complex.norm_real]
        exact mul_le_mul (mul_le_mul (hBv x hx) (hBD x hx j) (norm_nonneg _) (by positivity))
          (hBh x hx) (norm_nonneg _) (by positivity)
    · intro x hx
      rw [htsg] at hx
      exact (hf j x hx).differentiableAt
    · intro x _
      exact (hg x).differentiableAt
  -- the sum of the derivative terms is real
  set r : R3 → ℝ := fun x => -(k ^ 2 * ‖v x‖ ^ 2) + ∑ j : Fin 3, ‖fderiv ℝ v x (b j)‖ ^ 2
  have hsum : ∀ x, ∑ j : Fin 3, fderiv ℝ (f j) x (b j) * g x = ((r x * h x : ℝ) : ℂ) := by
    intro x
    by_cases hx : x ∈ K
    · have hfx : ∀ j, fderiv ℝ (f j) x (b j) = f' j x (b j) := fun j => by
        rw [(hf j x hx).fderiv]
      simp only [hfx, hf'v]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_raw2_basis k b hR hXsub η u (hKE x hx)]
      simp only [g, r]
      have hz : ∀ z : ℂ, z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [Complex.mul_conj, Complex.sq_norm]
      have h1 : conj (v x) * (-((k : ℂ) ^ 2) * v x) = ((-(k ^ 2 * ‖v x‖ ^ 2) : ℝ) : ℂ) := by
        rw [show conj (v x) * (-((k : ℂ) ^ 2) * v x) = -((k : ℂ) ^ 2) * (v x * conj (v x)) by
          ring, hz]
        push_cast; ring
      rw [h1]
      simp_rw [hz]
      push_cast
      ring
    · rw [hg0 x hx]
      simp only [mul_zero, Finset.sum_const_zero, r, image_eq_zero_of_notMem_tsupport hx]
      simp
  have hfsum : (fun x => ∑ j : Fin 3, conj (v x) * fderiv ℝ v x (b j) *
      (fderiv ℝ h x (b j) : ℂ)) = fun x => ∑ j : Fin 3, f j x * fderiv ℝ g x (b j) :=
    funext fun x => by simp only [f, hgd]
  have hint1 : ∀ j ∈ Finset.univ, Integrable fun x => f j x * fderiv ℝ g x (b j) := fun j _ =>
    integrable_of_compact_bound hK (fun x hx => by rw [hgd, hfd0 x hx]; simp)
      (((hfm j).mul (by
        have : Continuous fun x => fderiv ℝ g x (b j) := by
          simp_rw [hgd]
          exact Complex.continuous_ofReal.comp ((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.comp hfd_cont)
        exact this.aestronglyMeasurable))) (C := Bv * BD * Bh') fun x hx => by
      rw [norm_mul, hgd, Complex.norm_real]
      simp only [f, norm_mul, Complex.norm_conj]
      exact mul_le_mul (mul_le_mul (hBv x hx) (hBD x hx j) (norm_nonneg _) (by positivity))
        (hBh'j x hx j) (norm_nonneg _) (by positivity)
  have hintS : Integrable fun x => ∑ j : Fin 3, conj (v x) * fderiv ℝ v x (b j) *
      (fderiv ℝ h x (b j) : ℂ) := by
    rw [hfsum]; exact integrable_finsetSum _ hint1
  refine (integral_im hintS).trans ?_
  calc (∫ x, ∑ j : Fin 3, conj (v x) * fderiv ℝ v x (b j) * (fderiv ℝ h x (b j) : ℂ)).im
      = (∑ j : Fin 3, ∫ x, f j x * fderiv ℝ g x (b j)).im := by
        rw [hfsum, integral_finsetSum _ hint1]
    _ = (-∫ x, ∑ j : Fin 3, fderiv ℝ (f j) x (b j) * g x).im := by
        rw [integral_finsetSum _ hint2, ← Finset.sum_neg_distrib]
        simp only [hibp]
    _ = 0 := by
        simp_rw [hsum]
        rw [integral_complex_ofReal]
        simp

/-! ### Radial test functions -/

/-- The radial flux density `Im (conj v(x) · ∂_x v(x))` (the derivative applied to `x` itself). -/
def fluxDensity (k : ℝ) {X : Set R3} {hX : MeasurableSet X} (η : SupportedL2 X hX)
    (u : LInfR3 X) (x : R3) : ℝ :=
  (conj (helmholtzVolumeRaw k η u x) * fderiv ℝ (helmholtzVolumeRaw k η u) x x).im

/-- A `C¹` profile vanishing on `(-∞, a]`, `a > 0`, composed with the norm. -/
theorem contDiff_comp_norm {P : ℝ → ℝ} (hP : ContDiff ℝ 1 P) {a : ℝ} (ha : 0 < a)
    (hP0 : ∀ t ≤ a, P t = 0) : ContDiff ℝ 1 fun x : R3 => P ‖x‖ := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < a
  · have hev : (fun x : R3 => P ‖x‖) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      exact hP0 _ (le_of_lt hy)
    exact (contDiffAt_const).congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hx; exact hx ha
    exact hP.contDiffAt.comp x (contDiffAt_norm ℝ hx0)

theorem fderiv_comp_norm {P : ℝ → ℝ} (hP : ContDiff ℝ 1 P) {x : R3} (hx : x ≠ 0) (w : R3) :
    fderiv ℝ (fun x : R3 => P ‖x‖) x w = deriv P ‖x‖ * (‖x‖⁻¹ * ⟪x, w⟫) := by
  have h1 : HasFDerivAt (fun x : R3 => P ‖x‖)
      ((deriv P ‖x‖) • (‖x‖⁻¹ • innerSL ℝ x)) x := by
    have hd : HasDerivAt P (deriv P ‖x‖) ‖x‖ :=
      ((hP.differentiable one_ne_zero) ‖x‖).hasDerivAt
    refine (hd.hasFDerivAt.comp x (hasFDerivAt_norm_R3 hx)).congr_fderiv ?_
    ext w
    simp only [coe_comp', Function.comp_apply, smul_apply, innerSL_apply_apply,
      toSpanSingleton_apply, smul_eq_mul]
    ring
  rw [h1.fderiv]
  simp [smul_eq_mul]

/-- `x ↦ ∂_x v(x)` (the derivative applied to `x`) is continuous off the ball. -/
theorem continuousOn_fderiv_self (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (u : LInfR3 X) :
    ContinuousOn (fun x => fderiv ℝ (helmholtzVolumeRaw k η u) x x) {x : R3 | R < ‖x‖} := by
  set b := EuclideanSpace.basisFun (Fin 3) ℝ
  have heq : (fun x => fderiv ℝ (helmholtzVolumeRaw k η u) x x) = fun x =>
      ∑ j : Fin 3, (⟪b j, x⟫ : ℂ) * fderiv ℝ (helmholtzVolumeRaw k η u) x (b j) := by
    funext x
    rw [show fderiv ℝ (helmholtzVolumeRaw k η u) x x =
      fderiv ℝ (helmholtzVolumeRaw k η u) x (∑ i, ⟪b i, x⟫ • b i) by rw [b.sum_repr' x]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Complex.real_smul]
  rw [heq]
  refine continuousOn_finsetSum _ fun j _ => ?_
  refine (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).continuousOn.mul ?_
  exact fun x hx =>
    (hasFDerivAt_partial_raw k hR hXsub η u (b j) hx).continuousAt.continuousWithinAt

theorem continuousOn_fluxDensity (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (u : LInfR3 X) : ContinuousOn (fluxDensity k η u) {x : R3 | R < ‖x‖} := by
  have hv : ContinuousOn (helmholtzVolumeRaw k η u) {x : R3 | R < ‖x‖} := fun x hx =>
    (hasFDerivAt_raw_exterior k hR hXsub η u hx).continuousAt.continuousWithinAt
  exact Complex.continuous_im.comp_continuousOn
    ((Complex.continuous_conj.comp_continuousOn hv).mul (continuousOn_fderiv_self k hR hXsub η u))

theorem norm_fluxDensity_le (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (u : LInfR3 X) {δ : ℝ} (hδ : 0 < δ) {x : R3} (hx : R + δ ≤ ‖x‖) :
    |fluxDensity k η u x| ≤
      k ^ 2 * ((4 * Real.pi * δ)⁻¹ * ∫ y in X, ‖(η : L2R 3) y * u y‖) *
        (k ^ 2 * ((4 * Real.pi * δ)⁻¹ * (|k| + δ⁻¹) * ∫ y in X, ‖(η : L2R 3) y * u y‖)) *
          ‖x‖ := by
  unfold fluxDensity
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, mul_assoc]
  refine mul_le_mul (norm_raw_le k hXsub η u hδ hx) ?_ (by positivity) (by positivity)
  exact ((fderiv ℝ _ x).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_raw_le k hR hXsub η u hδ hx) (norm_nonneg _))

/-- The radial flux integrand is integrable for a profile whose derivative is continuous and
vanishes off `[a, B]`, `a > R`. -/
theorem integrable_flux_mul (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X)
    {D : ℝ → ℝ} (hD : Continuous D) {a B : ℝ} (ha : R < a)
    (hD0 : ∀ t, t < a ∨ B < t → D t = 0) :
    Integrable fun x : R3 => fluxDensity k η u x * (D ‖x‖ / ‖x‖) := by
  set K : Set R3 := {x | a ≤ ‖x‖} ∩ closedBall (0 : R3) B
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const continuous_norm)
  have hKE : ∀ x ∈ K, R < ‖x‖ := fun x hx => lt_of_lt_of_le ha hx.1
  set δ : ℝ := a - R
  have hδ : 0 < δ := by simp only [δ]; linarith
  obtain ⟨MD, hMD⟩ := (isCompact_Icc (a := a) (b := B)).exists_bound_of_continuousOn
    hD.continuousOn
  set A0 : ℝ := ∫ y in X, ‖(η : L2R 3) y * u y‖
  set Bf : ℝ := k ^ 2 * ((4 * Real.pi * δ)⁻¹ * A0) *
    (k ^ 2 * ((4 * Real.pi * δ)⁻¹ * (|k| + δ⁻¹) * A0))
  have hA0 : 0 ≤ A0 := integral_nonneg fun _ => norm_nonneg _
  have hBf : 0 ≤ Bf := by positivity
  have ha0 : 0 < a := lt_trans hR ha
  refine integrable_of_compact_bound hK (fun x hx => ?_) ?_ (C := Bf * B * (MD * a⁻¹))
    (fun x hx => ?_)
  · have : ‖x‖ < a ∨ B < ‖x‖ := by
      by_contra hc
      push Not at hc
      exact hx ⟨hc.1, by rw [mem_closedBall, dist_zero_right]; exact hc.2⟩
    rw [hD0 _ this, zero_div, mul_zero]
  · refine ContinuousOn.aestronglyMeasurable ?_ hK.measurableSet
    refine ((continuousOn_fluxDensity k hR hXsub η u).mono fun x hx => hKE x hx).mul ?_
    refine (hD.comp continuous_norm).continuousOn.div continuous_norm.continuousOn fun x hx => ?_
    exact (lt_trans hR (hKE x hx)).ne'
  · have hxa : a ≤ ‖x‖ := hx.1
    have hxB : ‖x‖ ≤ B := by have := hx.2; rwa [mem_closedBall, dist_zero_right] at this
    have hx0 : 0 < ‖x‖ := lt_of_lt_of_le ha0 hxa
    have hB0 : 0 ≤ B := (norm_nonneg x).trans hxB
    rw [norm_mul, norm_div, norm_norm, Real.norm_eq_abs]
    have h1 := norm_fluxDensity_le k hR hXsub η u hδ (x := x) (by simp only [δ]; linarith)
    have h2 : ‖D ‖x‖‖ ≤ MD := hMD _ ⟨hxa, hxB⟩
    refine mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hxB hBf)) ?_ (by positivity)
      (mul_nonneg hBf hB0)
    rw [div_eq_mul_inv]
    exact mul_le_mul h2 (inv_anti₀ ha0 hxa) (by positivity) ((norm_nonneg _).trans h2)
/-- **Flux conservation, radial form.** Two `C¹` profiles that are `0` on `(-∞, a]` (`a > R`) and
`1` on `[B, ∞)` give the same flux integral. -/
theorem flux_radial_eq (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X)
    {P₁ P₂ : ℝ → ℝ} (hP₁ : ContDiff ℝ 1 P₁) (hP₂ : ContDiff ℝ 1 P₂) {a B : ℝ} (ha : R < a)
    (h₁0 : ∀ t ≤ a, P₁ t = 0) (h₂0 : ∀ t ≤ a, P₂ t = 0) (h₁1 : ∀ t, B ≤ t → P₁ t = 1)
    (h₂1 : ∀ t, B ≤ t → P₂ t = 1) :
    ∫ x, fluxDensity k η u x * (deriv P₁ ‖x‖ / ‖x‖) =
      ∫ x, fluxDensity k η u x * (deriv P₂ ‖x‖ / ‖x‖) := by
  have ha0 : 0 < a := lt_trans hR ha
  -- derivatives of the profiles vanish off `[a, B]`
  have hd0 : ∀ {Q : ℝ → ℝ}, (∀ t ≤ a, Q t = 0) → (∀ t, B ≤ t → Q t = 1) →
      ∀ t, t < a ∨ B < t → deriv Q t = 0 := by
    intro Q hQ0 hQ1 t ht
    rcases ht with ht | ht
    · have hev : Q =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds ht] with s hs using hQ0 s (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const]
    · have hev : Q =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds ht] with s hs using hQ1 s (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const]
  have hI₁ := integrable_flux_mul k hR hXsub η u (hP₁.continuous_deriv le_rfl) ha (hd0 h₁0 h₁1)
  have hI₂ := integrable_flux_mul k hR hXsub η u (hP₂.continuous_deriv le_rfl) ha (hd0 h₂0 h₂1)
  set P : ℝ → ℝ := fun t => P₁ t - P₂ t
  have hP : ContDiff ℝ 1 P := hP₁.sub hP₂
  have hP0 : ∀ t ≤ a, P t = 0 := fun t ht => by simp [P, h₁0 t ht, h₂0 t ht]
  have hP1 : ∀ t, B ≤ t → P t = 0 := fun t ht => by simp [P, h₁1 t ht, h₂1 t ht]
  have hdP : ∀ t, deriv P t = deriv P₁ t - deriv P₂ t := fun t =>
    deriv_sub ((hP₁.differentiable one_ne_zero) t) ((hP₂.differentiable one_ne_zero) t)
  set h : R3 → ℝ := fun x => P ‖x‖
  have hh : ContDiff ℝ 1 h := contDiff_comp_norm hP ha0 hP0
  have hhc : HasCompactSupport h := HasCompactSupport.intro (isCompact_closedBall 0 B)
    fun x hx => hP1 _ (by
      rw [mem_closedBall, dist_zero_right, not_le] at hx; exact le_of_lt hx)
  have hsupp : ∀ x ∈ tsupport h, a ≤ ‖x‖ := by
    have : tsupport h ⊆ {x | a ≤ ‖x‖} := closure_minimal (fun y hy => by
      by_contra hc; simp only [mem_setOf_eq, not_le] at hc; exact hy (hP0 _ hc.le))
      (isClosed_le continuous_const continuous_norm)
    exact fun x hx => this hx
  set b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hflux := im_integral_flux_eq_zero k b hR hXsub η u hh hhc ha hsupp
  have hpt : ∀ x, (∑ j : Fin 3, conj (helmholtzVolumeRaw k η u x) *
      fderiv ℝ (helmholtzVolumeRaw k η u) x (b j) * (fderiv ℝ h x (b j) : ℂ)).im =
        fluxDensity k η u x * (deriv P ‖x‖ / ‖x‖) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have hev : h =ᶠ[𝓝 (0 : R3)] fun _ => 0 := by
        filter_upwards [ball_mem_nhds (0 : R3) ha0] with y hy
        rw [mem_ball, dist_zero_right] at hy
        exact hP0 _ (le_of_lt hy)
      rw [hev.fderiv_eq]
      simp
    · have hfd : ∀ w, fderiv ℝ h x w = deriv P ‖x‖ * (‖x‖⁻¹ * ⟪x, w⟫) :=
        fun w => fderiv_comp_norm hP hx w
      have hsumC : (∑ j : Fin 3, conj (helmholtzVolumeRaw k η u x) *
          fderiv ℝ (helmholtzVolumeRaw k η u) x (b j) * (fderiv ℝ h x (b j) : ℂ)) =
          (conj (helmholtzVolumeRaw k η u x) * fderiv ℝ (helmholtzVolumeRaw k η u) x x) *
            ((deriv P ‖x‖ * ‖x‖⁻¹ : ℝ) : ℂ) := by
        rw [show fderiv ℝ (helmholtzVolumeRaw k η u) x x =
          fderiv ℝ (helmholtzVolumeRaw k η u) x (∑ i, ⟪b i, x⟫ • b i) by rw [b.sum_repr' x],
          map_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hfd, map_smul, Complex.real_smul, real_inner_comm]
        push_cast; ring
      rw [hsumC]
      unfold fluxDensity
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, div_eq_mul_inv]
      ring
  have hflux' : ∫ x, fluxDensity k η u x * (deriv P ‖x‖ / ‖x‖) = 0 := by
    rw [← hflux]; exact integral_congr_ae (Eventually.of_forall fun x => (hpt x).symm)
  have hsplit : (fun x : R3 => fluxDensity k η u x * (deriv P ‖x‖ / ‖x‖)) = fun x =>
      fluxDensity k η u x * (deriv P₁ ‖x‖ / ‖x‖) - fluxDensity k η u x * (deriv P₂ ‖x‖ / ‖x‖) :=
    funext fun x => by rw [hdP]; ring
  rw [hsplit, integral_sub hI₁ hI₂] at hflux'
  linarith

end MathlibExt.Analysis.Scattering.PhaselessSphere3D
