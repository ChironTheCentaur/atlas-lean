/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.IntegralGeometry.InteriorTomography2D
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Helgason's support theorem for the planar Radon transform (WIP)
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D

open MeasureTheory Set Filter Topology Real
open scoped ContDiff
open MathlibExt.Analysis.RadonTransformWanted.Analysis.RadonTransform
open MathlibExt.Analysis.IntegralGeometry.InteriorTomography2D

/-! ### Lines and squared norms -/

/-- The point at arc length `t` on the line with signed distance `p` and normal angle `θ`. -/
noncomputable def line (p θ t : ℝ) : ℝ × ℝ :=
  (p * Real.cos θ - t * Real.sin θ, p * Real.sin θ + t * Real.cos θ)

theorem radon_eq_integral_line (f : ℝ × ℝ → ℂ) (p θ : ℝ) :
    radon f (p, θ) = ∫ t : ℝ, f (line p θ t) := rfl

/-- The squared Euclidean norm on `ℝ × ℝ`. -/
def nsq (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

theorem nsq_line (p θ t : ℝ) : nsq (line p θ t) = p ^ 2 + t ^ 2 := line_sq p θ t

theorem nsq_nonneg (x : ℝ × ℝ) : 0 ≤ nsq x := by unfold nsq; positivity

/-- The sup norm controls the squared Euclidean norm. -/
theorem nsq_le_of_norm_le {x : ℝ × ℝ} {R : ℝ} (h : ‖x‖ ≤ R) : nsq x ≤ 2 * R ^ 2 := by
  have h1 : |x.1| ≤ R := le_trans (le_max_left _ _) h
  have h2 : |x.2| ≤ R := le_trans (le_max_right _ _) h
  have := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
  have := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
  unfold nsq; linarith

/-- A function vanishing outside `closedBall 0 R` (sup norm) vanishes where `nsq > 2 R²`. -/
theorem eq_zero_of_nsq {g : ℝ × ℝ → ℂ} {R : ℝ} (hg : ∀ x, R < ‖x‖ → g x = 0) {x : ℝ × ℝ}
    (hx : 2 * R ^ 2 < nsq x) : g x = 0 := by
  apply hg
  by_contra h
  push Not at h
  linarith [nsq_le_of_norm_le h]

/-- Points far along a line have large sup norm: `|t| ≤ 2 ‖line p θ t‖`. -/
theorem abs_le_two_mul_norm_line (p θ t : ℝ) : |t| ≤ 2 * ‖line p θ t‖ := by
  have ht : t = -(line p θ t).1 * Real.sin θ + (line p θ t).2 * Real.cos θ := by
    simp only [line]
    have := Real.sin_sq_add_cos_sq θ
    linear_combination (-t) * this
  have h1 : |(line p θ t).1| ≤ ‖line p θ t‖ := le_max_left _ _
  have h2 : |(line p θ t).2| ≤ ‖line p θ t‖ := le_max_right _ _
  calc |t| = |-(line p θ t).1 * Real.sin θ + (line p θ t).2 * Real.cos θ| := by rw [← ht]
    _ ≤ |(line p θ t).1| * |Real.sin θ| + |(line p θ t).2| * |Real.cos θ| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_neg]
    _ ≤ |(line p θ t).1| * 1 + |(line p θ t).2| * 1 := by
        gcongr
        · exact Real.abs_sin_le_one θ
        · exact Real.abs_cos_le_one θ
    _ ≤ 2 * ‖line p θ t‖ := by linarith

/-! ### Complex polar identity and the radial support theorem -/

/-- `∫_{r > 0} r Φ (r²) dr = (1/2) ∫_{u > 0} Φ u du`, complex-valued. -/
theorem integral_Ioi_mul_sq_complex (Φ : ℝ → ℂ) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) * Φ (r ^ 2) = (1 / 2 : ℂ) * ∫ u in Ioi (0 : ℝ), Φ u := by
  have h := integral_comp_rpow_Ioi_of_pos (g := Φ) (p := (2 : ℝ)) two_pos
  rw [← h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  have h1 : r ^ ((2 : ℝ) - 1) = r := by norm_num
  have h2 : r ^ (2 : ℝ) = r ^ 2 := by norm_num
  simp only [h1, h2, Complex.real_smul]
  push_cast
  ring

/-- **Polar coordinates for radial integrands**, complex-valued:
`∫_{ℝ²} Φ (y₁² + y₂²) dy = π ∫_{u > 0} Φ u du`. -/
theorem integral_sq_add_sq_complex (Φ : ℝ → ℂ) :
    ∫ y : ℝ × ℝ, Φ (y.1 ^ 2 + y.2 ^ 2) = (π : ℂ) * ∫ u in Ioi (0 : ℝ), Φ u := by
  rw [← integral_comp_polarCoord_symm]
  have hsymm : ∀ p : ℝ × ℝ,
      (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
    intro p
    simp only [polarCoord_symm_apply]
    have := Real.sin_sq_add_cos_sq p.2
    linear_combination p.1 ^ 2 * this
  simp_rw [hsymm, Complex.real_smul]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have := integral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioo (-π) π)) (fun r : ℝ => (r : ℂ) * Φ (r ^ 2))
    (fun _ : ℝ => (1 : ℂ))
  simp only [mul_one] at this
  rw [this, integral_Ioi_mul_sq_complex]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
    Real.volume_real_Ioo, Complex.real_smul, mul_one]
  rw [max_eq_left (by linarith [Real.pi_pos])]
  push_cast
  ring

/-- **Radial support theorem.** Let `Φ` be continuous and vanish for large arguments. If
`∫ Φ (q + t²) dt = 0` for every `q > A²` (the Radon transform of `x ↦ Φ (|x|²)` vanishes on every
line at distance `> A` from the origin), then `Φ s = 0` for every `s > A²`. -/
theorem radial_support {Φ : ℝ → ℂ} (hΦ : Continuous Φ) {M : ℝ} (hM : ∀ s, M < s → Φ s = 0)
    {A : ℝ} (h : ∀ q, A ^ 2 < q → ∫ t : ℝ, Φ (q + t ^ 2) = 0) :
    ∀ s, A ^ 2 < s → Φ s = 0 := by
  -- the compact-support integrability of `y ↦ Φ (c + |y|²)`
  have hint2 : ∀ c : ℝ, Integrable fun y : ℝ × ℝ => Φ (c + (y.1 ^ 2 + y.2 ^ 2)) := by
    intro c
    apply Continuous.integrable_of_hasCompactSupport (hΦ.comp (by fun_prop))
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) (|M| + |c| + 1))
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, not_le, Prod.norm_def] at hy
    apply hM
    have hsq : (|M| + |c| + 1) ^ 2 < y.1 ^ 2 + y.2 ^ 2 := by
      rcases lt_max_iff.mp hy with h | h
      · rw [Real.norm_eq_abs] at h
        have := pow_lt_pow_left₀ h (by positivity) two_ne_zero
        rw [sq_abs] at this
        nlinarith [sq_nonneg y.2]
      · rw [Real.norm_eq_abs] at h
        have := pow_lt_pow_left₀ h (by positivity) two_ne_zero
        rw [sq_abs] at this
        nlinarith [sq_nonneg y.1]
    nlinarith [neg_abs_le c, abs_nonneg c, le_abs_self M, abs_nonneg M]
  -- step 1: the tail integrals vanish
  have htail : ∀ s, A ^ 2 < s → ∫ u in Ioi (0 : ℝ), Φ (s + u) = 0 := by
    intro s hs
    have hfub : ∫ w : ℝ, ∫ t : ℝ, Φ (s + w ^ 2 + t ^ 2) =
        ∫ y : ℝ × ℝ, Φ (s + (y.1 ^ 2 + y.2 ^ 2)) := by
      rw [Measure.volume_eq_prod, integral_prod _
        (by simpa [Measure.volume_eq_prod] using hint2 s)]
      simp only [add_assoc]
    have hzero : ∫ w : ℝ, ∫ t : ℝ, Φ (s + w ^ 2 + t ^ 2) = 0 := by
      have : ∀ w : ℝ, ∫ t : ℝ, Φ (s + w ^ 2 + t ^ 2) = 0 := fun w =>
        h _ (by nlinarith [sq_nonneg w])
      simp [this]
    rw [hfub, integral_sq_add_sq_complex (fun u => Φ (s + u))] at hzero
    rcases mul_eq_zero.mp hzero with h0 | h0
    · exact absurd h0 (by exact_mod_cast Real.pi_ne_zero)
    · exact h0
  -- step 2: tails as interval integrals
  set K : ℝ := max M (A ^ 2) + 1
  have hK : ∀ s, s ≤ K → ∫ u in Ioi (0 : ℝ), Φ (s + u) = ∫ v in s..K, Φ v := by
    intro s hs
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 0 (K - s)) measurableSet_Ioi
      Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_left]
    · simp
    · intro u hu
      apply hM
      simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at hu
      have := hu.2 hu.1
      have : M ≤ max M (A ^ 2) := le_max_left _ _
      linarith
  intro s hs
  by_cases hsK : K ≤ s
  · exact hM s (by have := le_max_left M (A ^ 2); linarith)
  push Not at hsK
  -- the function `J σ = ∫_σ^K Φ` vanishes near `s`
  have hJ : (fun σ => ∫ v in σ..K, Φ v) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hs hsK] with σ hσ
    rw [← hK σ hσ.2.le, htail σ hσ.1]
  have hderiv : HasDerivAt (fun σ => ∫ v in σ..K, Φ v) (-Φ s) s :=
    intervalIntegral.integral_hasDerivAt_left (hΦ.intervalIntegrable _ _)
      (hΦ.stronglyMeasurableAtFilter _ _) hΦ.continuousAt
  have h0 : HasDerivAt (fun σ => ∫ v in σ..K, Φ v) 0 s :=
    (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hJ
  have := hderiv.unique h0
  simpa using this

/-! ### Compact support along lines -/

/-- A compactly supported function vanishes outside some sup-norm ball. -/
theorem exists_radius_of_hasCompactSupport {E : Type*} [Zero E] {g : ℝ × ℝ → E}
    (hg : HasCompactSupport g) : ∃ R : ℝ, 0 < R ∧ ∀ x, R < ‖x‖ → x ∉ tsupport g := by
  obtain ⟨r, hr⟩ := hg.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max r 1, by positivity, fun x hx hmem => ?_⟩
  have := hr hmem
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith [le_max_left r 1]

/-- A continuous function vanishing outside a ball is integrable along every line. -/
theorem integrable_comp_line {g : ℝ × ℝ → ℂ} (hg : Continuous g) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → g x = 0) (p θ : ℝ) : Integrable fun t => g (line p θ t) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact hg.comp (by unfold line; fun_prop)
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (2 * R))
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right, not_le, Real.norm_eq_abs] at ht
    apply hR
    linarith [abs_le_two_mul_norm_line p θ t]

/-- The cutoff used to dominate integrands along lines. -/
noncomputable def lineCutoff {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : ℝ) where
  rIn := 2 * R
  rOut := 2 * R + 1
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

theorem lineCutoff_eq_one {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : |t| ≤ 2 * R) :
    lineCutoff hR t = 1 :=
  (lineCutoff hR).one_of_mem_closedBall (by
    change dist t 0 ≤ 2 * R
    rwa [Real.dist_eq, sub_zero])

/-! ### Differentiation of the Radon transform in the distance variable -/

/-- The unit normal `(cos θ, sin θ)`. -/
noncomputable def nrm (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- The unit tangent `(-sin θ, cos θ)`. -/
noncomputable def tng (θ : ℝ) : ℝ × ℝ := (-Real.sin θ, Real.cos θ)

theorem hasDerivAt_line_p (p θ t : ℝ) : HasDerivAt (fun p => line p θ t) (nrm θ) p := by
  unfold line nrm
  refine HasDerivAt.prodMk ?_ ?_
  · simpa using ((hasDerivAt_id p).mul_const (Real.cos θ)).sub_const (t * Real.sin θ)
  · simpa using ((hasDerivAt_id p).mul_const (Real.sin θ)).add_const (t * Real.cos θ)

theorem hasDerivAt_line_t (p θ t : ℝ) : HasDerivAt (fun t => line p θ t) (tng θ) t := by
  unfold line tng
  refine HasDerivAt.prodMk ?_ ?_
  · simpa using ((hasDerivAt_id t).mul_const (Real.sin θ)).const_sub (p * Real.cos θ)
  · simpa using ((hasDerivAt_id t).mul_const (Real.cos θ)).const_add (p * Real.sin θ)

theorem norm_nrm_le (θ : ℝ) : ‖nrm θ‖ ≤ 1 := by
  simp only [nrm, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  exact ⟨Real.abs_cos_le_one θ, Real.abs_sin_le_one θ⟩

section Deriv

variable {f : ℝ × ℝ → ℂ}

/-- **The distance derivative of the Radon transform** is the Radon transform of the normal
derivative. -/
theorem hasDerivAt_radon (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (p θ : ℝ) :
    HasDerivAt (fun p => radon f (p, θ)) (radon (fun x => fderiv ℝ f x (nrm θ)) (p, θ)) p := by
  obtain ⟨R, hR, hRs⟩ := exists_radius_of_hasCompactSupport hfc
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hcd.bounded_above_of_compact_support (hfc.fderiv (𝕜 := ℝ))
  have hf0 : ∀ x, R < ‖x‖ → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (hRs x hx)
  have hd0 : ∀ x, R < ‖x‖ → fderiv ℝ f x = 0 := fun x hx => fderiv_of_notMem_tsupport ℝ (hRs x hx)
  have hbound : ∀ q t, ‖fderiv ℝ f (line q θ t) (nrm θ)‖ ≤ C * lineCutoff hR t := by
    intro q t
    by_cases ht : |t| ≤ 2 * R
    · rw [lineCutoff_eq_one hR ht, mul_one]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      calc ‖fderiv ℝ f (line q θ t)‖ * ‖nrm θ‖ ≤ C * 1 := by
            gcongr
            · exact (norm_nonneg _).trans (hC 0)
            · exact hC _
            · exact norm_nrm_le θ
        _ = C := mul_one C
    · push Not at ht
      rw [hd0 _ (by linarith [abs_le_two_mul_norm_line q θ t])]
      simp only [zero_apply, norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans (hC 0)) (lineCutoff hR).nonneg
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun q t => f (line q θ t)) (F' := fun q t => fderiv ℝ f (line q θ t) (nrm θ))
    (x₀ := p) (bound := fun t => C * lineCutoff hR t) (s := univ) univ_mem
    (Eventually.of_forall fun q =>
      (hf.continuous.comp (by unfold line; fun_prop)).aestronglyMeasurable)
    (integrable_comp_line hf.continuous hf0 p θ)
    ((Continuous.clm_apply (hcd.comp (by unfold line; fun_prop)) continuous_const
      ).aestronglyMeasurable)
    (Eventually.of_forall fun t q _ => hbound q t)
    (((lineCutoff hR).continuous.integrable_of_hasCompactSupport
      (lineCutoff hR).hasCompactSupport).const_mul C)
    (Eventually.of_forall fun t q _ =>
      (hfd (line q θ t)).hasFDerivAt.comp_hasDerivAt q (hasDerivAt_line_p q θ t))
  exact key.2

/-- The integral of a tangential derivative along the line vanishes. -/
theorem radon_fderiv_tng (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (p θ : ℝ) :
    radon (fun x => fderiv ℝ f x (tng θ)) (p, θ) = 0 := by
  obtain ⟨R, hR, hRs⟩ := exists_radius_of_hasCompactSupport hfc
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hf0 : ∀ x, R < ‖x‖ → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (hRs x hx)
  have hd0 : ∀ x, R < ‖x‖ → fderiv ℝ f x (tng θ) = 0 := fun x hx => by
    rw [fderiv_of_notMem_tsupport ℝ (hRs x hx)]; rfl
  rw [radon_eq_integral_line]
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t => (hfd (line p θ t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line_t p θ t))
    (integrable_comp_line (hcd.clm_apply continuous_const) hd0 p θ)
    (integrable_comp_line hf.continuous hf0 p θ)

end Deriv

/-! ### The Cauchy–Riemann operator `∂_z` -/

/-- `∂_z f = (1/2) (∂₁ f - i ∂₂ f)`. -/
noncomputable def dz (f : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f x (1, 0) - Complex.I * fderiv ℝ f x (0, 1))

/-- Decomposition of `∂₁ - i ∂₂` into normal and tangential derivatives. -/
theorem fderiv_decomp (L : ℝ × ℝ →L[ℝ] ℂ) (θ : ℝ) :
    L (1, 0) - Complex.I * L (0, 1) =
      ((Real.cos θ : ℂ) - Complex.I * Real.sin θ) * L (nrm θ) +
        (-(Real.sin θ : ℂ) - Complex.I * Real.cos θ) * L (tng θ) := by
  have hn : nrm θ = Real.cos θ • ((1 : ℝ), (0 : ℝ)) + Real.sin θ • ((0 : ℝ), (1 : ℝ)) := by
    simp [nrm]
  have ht : tng θ = (-Real.sin θ) • ((1 : ℝ), (0 : ℝ)) + Real.cos θ • ((0 : ℝ), (1 : ℝ)) := by
    simp [tng]
  rw [hn, ht, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  have h1 : ((Real.sin θ : ℂ)) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  linear_combination (-(L (1, 0)) + Complex.I * L (0, 1)) * h1 + 0 * Complex.I_sq

section Dz

variable {f : ℝ × ℝ → ℂ}

theorem contDiff_dz (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dz f) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  unfold dz
  exact contDiff_const.mul ((hD.clm_apply contDiff_const).sub
    (contDiff_const.mul (hD.clm_apply contDiff_const)))

theorem dz_eq_zero_of_notMem_tsupport {x : ℝ × ℝ} (hx : x ∉ tsupport f) : dz f x = 0 := by
  simp [dz, fderiv_of_notMem_tsupport ℝ hx]

theorem hasCompactSupport_dz (hfc : HasCompactSupport f) : HasCompactSupport (dz f) :=
  HasCompactSupport.intro hfc fun _ hx => dz_eq_zero_of_notMem_tsupport hx

/-- **`∂_z` intertwines with the distance derivative**:
`R (∂_z f) (p, θ) = (1/2) e^{-iθ} ∂_p R f (p, θ)`. -/
theorem radon_dz (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (p θ : ℝ) :
    radon (dz f) (p, θ) =
      (1 / 2 : ℂ) * ((Real.cos θ : ℂ) - Complex.I * Real.sin θ) *
        radon (fun x => fderiv ℝ f x (nrm θ)) (p, θ) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  obtain ⟨R, hR, hRs⟩ := exists_radius_of_hasCompactSupport hfc
  have hcd : Continuous (fderiv ℝ f) := hf1.continuous_fderiv one_ne_zero
  have hd0 : ∀ v, ∀ x, R < ‖x‖ → fderiv ℝ f x v = 0 := fun v x hx => by
    rw [fderiv_of_notMem_tsupport ℝ (hRs x hx)]; rfl
  have hint : ∀ v, Integrable fun t => fderiv ℝ f (line p θ t) v := fun v =>
    integrable_comp_line (hcd.clm_apply continuous_const) (hd0 v) p θ
  have hpt : ∀ t, dz f (line p θ t) =
      (1 / 2 : ℂ) * ((Real.cos θ : ℂ) - Complex.I * Real.sin θ) *
          fderiv ℝ f (line p θ t) (nrm θ) +
        (1 / 2 : ℂ) * (-(Real.sin θ : ℂ) - Complex.I * Real.cos θ) *
          fderiv ℝ f (line p θ t) (tng θ) := by
    intro t
    simp only [dz, fderiv_decomp _ θ]
    ring
  rw [radon_eq_integral_line, funext hpt, integral_add ((hint _).const_mul _)
    ((hint _).const_mul _), integral_const_mul, integral_const_mul]
  have := radon_fderiv_tng hf1 hfc p θ
  rw [radon_eq_integral_line] at this
  rw [this, mul_zero, add_zero]
  rfl

/-- Vanishing of the Radon transform on all lines at distance `> A` passes to `∂_z f`. -/
theorem radon_dz_eq_zero (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {A : ℝ}
    (h : ∀ p θ : ℝ, A < |p| → radon f (p, θ) = 0) :
    ∀ p θ : ℝ, A < |p| → radon (dz f) (p, θ) = 0 := by
  intro p θ hp
  rw [radon_dz hf hfc]
  have hopen : IsOpen {q : ℝ | A < |q|} := isOpen_lt continuous_const continuous_abs
  have hev : (fun q => radon f (q, θ)) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact h q θ hq
  have h1 := hasDerivAt_radon (hf.of_le (by simp)) hfc p θ
  have h2 : HasDerivAt (fun q => radon f (q, θ)) 0 p :=
    (hasDerivAt_const p (0 : ℂ)).congr_of_eventuallyEq hev
  rw [h1.unique h2, mul_zero]

end Dz

end MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D
