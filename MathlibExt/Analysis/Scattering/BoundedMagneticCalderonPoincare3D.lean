/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D

/-!
# Krupchyk–Uhlmann bounded magnetic Calderón in 3D: the Poincaré lemma (rung M5a)

Krupchyk–Uhlmann (arXiv:1206.4727, Comm. Math. Phys. 327 (2014)), §3: a bounded curl-free field
`W` supported in `closedBall 0 R` is a gradient `W = ∇ψ` with `ψ` bounded and `ψ = 0` off the
ball. This is published mathematics; the file is a formalization.

Route: the radial potential `ψ(x) = -∫_{t > 1} W(t x)·x dt` integrates `W` along the ray from `x`
to infinity, so `ψ(x) = 0` as soon as `|x| > R`. For a test function `φ`, rescaling `y = t x`,
the curl identity applied to the test functions `yⱼ φ(y/t)` and the fundamental theorem of
calculus in `t` for `t⁻² φ(y/t)` give `∫ ψ ∂ₖφ = -∫ Wₖ φ`.

## Main results

* `radPot`: the radial potential.
* `radPot_eq_zero`, `norm_radPot_le`, `stronglyMeasurable_radPot`.
* `curl_step`, `integral_rescale`, `integral_hK`, `integral_ray_eq`: the three ingredients.
* `integral_radPot_mul_pd`: `∫ ψ ∂ₖφ = -∫ Wₖ φ` for every test function `φ`.
* `exists_gradient_of_curlEqDistr` (headline): `A₁ - A₂ = ∇ψ` weakly, `ψ` bounded, measurable and
  `0` off `closedBall 0 R`, for bounded measurable `A₁, A₂` vanishing off the ball with
  `CurlEqDistr A₁ A₂`. Rung M5b uses `ψ` for the gauge transformation.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D

open MeasureTheory Metric Real Filter Topology Set
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D (pd_scale)
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D (pd_mul)

section Calc

theorem fderiv_apply_eq_sum (φ : R3 → ℂ) (p v : R3) :
    fderiv ℝ φ p v = ∑ j, (v j : ℂ) * pd j φ p := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp [map_sum, pd, Complex.real_smul]

theorem contDiff_coord (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) fun y : R3 ↦ ((y i : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem pd_coord (i j : Fin 3) (x : R3) :
    pd j (fun y : R3 ↦ ((y i : ℝ) : ℂ)) x = if j = i then 1 else 0 := by
  have h : HasFDerivAt (fun y : R3 ↦ ((y i : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  rw [pd, h.fderiv]
  simp
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem isTest_scale {φ : R3 → ℂ} (hφ : IsTest φ) {t : ℝ} (ht : t ≠ 0) :
    IsTest fun y ↦ φ (t⁻¹ • y) :=
  ⟨hφ.1.comp (contDiff_const_smul t⁻¹), hφ.2.comp_smul (inv_ne_zero ht)⟩

theorem isTest_coord_mul {φ : R3 → ℂ} (hφ : IsTest φ) (i : Fin 3) :
    IsTest fun y ↦ ((y i : ℝ) : ℂ) * φ y :=
  ⟨(contDiff_coord i).mul hφ.1, hφ.2.mul_left⟩

theorem pd_coord_mul {φ : R3 → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i j : Fin 3) (x : R3) :
    pd j (fun y ↦ ((y i : ℝ) : ℂ) * φ y) x =
      ((x i : ℝ) : ℂ) * pd j φ x + (if j = i then φ x else 0) := by
  rw [pd_mul (contDiff_coord i) hφ, pd_coord]
  split_ifs <;> simp

theorem pd_scale' {φ : R3 → ℂ} (hφ : Differentiable ℝ φ) (t : ℝ) (j : Fin 3) (y : R3) :
    pd j (fun y ↦ φ (t⁻¹ • y)) y = (t⁻¹ : ℂ) * pd j φ (t⁻¹ • y) := by
  have := congrFun (pd_scale hφ 1 t j) y
  simpa using this

end Calc

section Pot

/-- The radial potential `ψ(x) = -∫_{t > 1} W(t x)·x dt`. -/
def radPot (W : Fin 3 → R3 → ℂ) (x : R3) : ℂ :=
  -∫ t in Ioi (1 : ℝ), ∑ j, W j (t • x) * ((x j : ℝ) : ℂ)

variable {R a : ℝ} {W : Fin 3 → R3 → ℂ}

theorem norm_smul_gt {x : R3} (hx : R < ‖x‖) {t : ℝ} (ht : t ∈ Ioi (1 : ℝ)) : R < ‖t • x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.out])]
  nlinarith [ht.out, norm_nonneg x]

theorem radPot_eq_zero (hs : ∀ j x, x ∉ closedBall (0 : R3) R → W j x = 0) {x : R3}
    (hx : R < ‖x‖) : radPot W x = 0 := by
  rw [radPot, neg_eq_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hs j _ (by simpa using norm_smul_gt hx ht), zero_mul]

theorem norm_sum_W_le (hb : ∀ j x, ‖W j x‖ ≤ a) (y x : R3) :
    ‖∑ j, W j y * ((x j : ℝ) : ℂ)‖ ≤ 3 * a * ‖x‖ := by
  calc ‖∑ j, W j y * ((x j : ℝ) : ℂ)‖ ≤ ∑ j : Fin 3, a * ‖x‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (hb j y) (PiLp.norm_apply_le x j) (norm_nonneg _)
          ((norm_nonneg _).trans (hb j y))
    _ = 3 * a * ‖x‖ := by simp; ring

theorem norm_radPot_le (hR : 0 ≤ R) (hb : ∀ j x, ‖W j x‖ ≤ a)
    (hs : ∀ j x, x ∉ closedBall (0 : R3) R → W j x = 0) (x : R3) :
    ‖radPot W x‖ ≤ 3 * a * R := by
  have ha : 0 ≤ a := (norm_nonneg _).trans (hb 0 0)
  rcases eq_or_ne x 0 with rfl | hx0
  · have h0 : radPot W 0 = 0 := by simp [radPot]
    rw [h0, norm_zero]; positivity
  have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set T := max 1 (R / ‖x‖) with hT
  have hsplit : ∫ t in Ioi (1 : ℝ), ∑ j, W j (t • x) * ((x j : ℝ) : ℂ) =
      ∫ t in Ioc (1 : ℝ) T, ∑ j, W j (t • x) * ((x j : ℝ) : ℂ) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun t ht ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hTt : T < t := by
      by_contra h; exact ht.2 ⟨ht.1, not_lt.1 h⟩
    have hRt : R < ‖t • x‖ := by
      have h1 : R / ‖x‖ < t := lt_of_le_of_lt (le_max_right _ _) hTt
      rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1.out])]
      rwa [div_lt_iff₀ hxp] at h1
    rw [hs j _ (by simpa using hRt), zero_mul]
  rw [radPot, norm_neg, hsplit]
  have hbd := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Ioc (1 : ℝ) T) measure_Ioc_lt_top (C := 3 * a * ‖x‖)
    (f := fun t ↦ ∑ j, W j (t • x) * ((x j : ℝ) : ℂ)) fun t _ ↦ norm_sum_W_le hb _ x
  refine hbd.trans ?_
  rw [Real.volume_real_Ioc, max_eq_left (by simp [hT])]
  have hT1 : (T - 1) * ‖x‖ ≤ R := by
    rcases le_total 1 (R / ‖x‖) with h | h
    · rw [hT, max_eq_right h]
      have := div_mul_cancel₀ R hxp.ne'
      nlinarith
    · rw [hT, max_eq_left h]; simpa using hR
  calc 3 * a * ‖x‖ * (T - 1) = 3 * a * ((T - 1) * ‖x‖) := by ring
    _ ≤ 3 * a * R := mul_le_mul_of_nonneg_left hT1 (by positivity)

theorem stronglyMeasurable_radPot (hm : ∀ j, StronglyMeasurable (W j)) :
    StronglyMeasurable (radPot W) := by
  have h : StronglyMeasurable (Function.uncurry fun (x : R3) (t : ℝ) ↦
      ∑ j, W j (t • x) * ((x j : ℝ) : ℂ)) := by
    refine Measurable.stronglyMeasurable (Finset.measurable_sum _ fun j _ ↦ ?_)
    exact ((hm j).measurable.comp (measurable_snd.smul measurable_fst)).mul
      (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        continuous_fst)).measurable
  exact (h.integral_prod_right (ν := volume.restrict (Ioi (1 : ℝ)))).neg

end Pot

section Weak

variable {R a : ℝ} {W : Fin 3 → R3 → ℂ}

theorem continuous_pd {φ : R3 → ℂ} (hφ : IsTest φ) (j : Fin 3) : Continuous (pd j φ) :=
  (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_pd {φ : R3 → ℂ} (hφ : IsTest φ) (j : Fin 3) :
    HasCompactSupport (pd j φ) :=
  hφ.2.fderiv_apply (𝕜 := ℝ) _

theorem integrable_mul_cont {f g : R3 → ℂ} (hf : Integrable f volume) (hg : Continuous g)
    (hgc : HasCompactSupport g) : Integrable (fun x ↦ f x * g x) volume := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  have := hf.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hC)
  simpa [mul_comm] using this

theorem continuous_coord_mul_pd {φ : R3 → ℂ} (hφ : IsTest φ) (i j : Fin 3) :
    Continuous fun y : R3 ↦ ((y i : ℝ) : ℂ) * pd j φ y :=
  (contDiff_coord i).continuous.mul (continuous_pd hφ j)

theorem hasCompactSupport_coord_mul_pd {φ : R3 → ℂ} (hφ : IsTest φ) (i j : Fin 3) :
    HasCompactSupport fun y : R3 ↦ ((y i : ℝ) : ℂ) * pd j φ y :=
  (hasCompactSupport_pd hφ j).mul_left

/-- The curl identity tested against `yⱼ χ`. -/
theorem curl_step (hWi : ∀ j, Integrable (W j) volume)
    (hc : ∀ φ, IsTest φ → ∀ j k, ∫ x, W k x * pd j φ x = ∫ x, W j x * pd k φ x)
    {χ : R3 → ℂ} (hχ : IsTest χ) (k : Fin 3) :
    ∑ j, ∫ y, W j y * (((y j : ℝ) : ℂ) * pd k χ y) =
      (∑ j, ∫ y, W k y * (((y j : ℝ) : ℂ) * pd j χ y)) + 2 * ∫ y, W k y * χ y := by
  have hE : ∀ j, (∫ y, W j y * (((y j : ℝ) : ℂ) * pd k χ y)) +
      (if k = j then ∫ y, W k y * χ y else 0) =
      (∫ y, W k y * (((y j : ℝ) : ℂ) * pd j χ y)) + ∫ y, W k y * χ y := by
    intro j
    by_cases hkj : k = j
    · subst hkj; simp
    have h1 := hc _ (isTest_coord_mul hχ j) k j
    simp only [pd_coord_mul hχ.1, mul_add, hkj, ↓reduceIte, add_zero] at h1
    simp only [hkj, ↓reduceIte, add_zero]
    rw [h1, integral_add
      (integrable_mul_cont (hWi k) (continuous_coord_mul_pd hχ j j)
        (hasCompactSupport_coord_mul_pd hχ j j))
      (integrable_mul_cont (hWi k) hχ.1.continuous hχ.2)]
  have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hE j
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  linear_combination hsum

/-- Rescaling `y = t x`. -/
theorem integral_rescale (hWi : ∀ j, Integrable (W j) volume) {φ : R3 → ℂ} (hφ : IsTest φ)
    (k : Fin 3) {t : ℝ} (ht : 0 < t) :
    ∫ x, (∑ j, W j (t • x) * ((x j : ℝ) : ℂ)) * pd k φ x =
      (((t ^ 3)⁻¹ : ℝ) : ℂ) *
        ∑ j, ∫ y, W j y * (((y j : ℝ) : ℂ) * pd k (fun y ↦ φ (t⁻¹ • y)) y) := by
  have hφt := isTest_scale hφ ht.ne'
  set f : R3 → ℂ := fun y ↦ ∑ j, W j y * (((y j : ℝ) : ℂ) * pd k (fun y ↦ φ (t⁻¹ • y)) y)
    with hf
  have hfx : ∀ x : R3, (∑ j, W j (t • x) * ((x j : ℝ) : ℂ)) * pd k φ x = f (t • x) := by
    intro x
    simp only [hf, pd_scale' (hφ.1.differentiable (by simp)), inv_smul_smul₀ ht.ne',
      PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    field_simp
    rw [mul_div_cancel_right₀ _ (by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0)]
  simp_rw [hfx]
  rw [Measure.integral_comp_smul, finrank_euclideanSpace_fin, hf,
    integral_finsetSum _ fun j _ ↦ integrable_mul_cont (hWi j) (continuous_coord_mul_pd hφt j k)
      (hasCompactSupport_coord_mul_pd hφt j k)]
  rw [abs_of_pos (by positivity), Complex.real_smul]

/-- The `t`-density `t⁻³ (2 φ(y/t) + t⁻¹ Σⱼ yⱼ ∂ⱼφ(y/t)) = -∂ₜ (t⁻² φ(y/t))`. -/
def hK (φ : R3 → ℂ) (y : R3) (t : ℝ) : ℂ :=
  (((t ^ 3)⁻¹ : ℝ) : ℂ) * (2 * φ (t⁻¹ • y) +
    ∑ j, ((y j : ℝ) : ℂ) * (((t⁻¹ : ℝ) : ℂ) * pd j φ (t⁻¹ • y)))

theorem hasDerivAt_scaledTest {φ : R3 → ℂ} (hφ : IsTest φ) (y : R3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ ↦ (((t ^ 2)⁻¹ : ℝ) : ℂ) * φ (t⁻¹ • y)) (-hK φ y t) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(↑2 * t ^ 1) / (t ^ 2) ^ 2) t :=
    (hasDerivAt_pow 2 t).fun_inv (pow_ne_zero 2 ht.ne')
  have h2 : HasDerivAt (fun t : ℝ ↦ t⁻¹ • y) ((-(t ^ 2)⁻¹) • y) t :=
    (hasDerivAt_inv ht.ne').smul_const y
  have hd := (hφ.1.differentiable (by simp)) (t⁻¹ • y)
  have h3 := hd.hasFDerivAt.comp_hasDerivAt t h2
  have h4 := h1.ofReal_comp.mul h3
  refine h4.congr_deriv ?_
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [hK, Function.comp_apply, map_smul, fderiv_apply_eq_sum, Complex.real_smul,
    Finset.mul_sum]
  push_cast
  field_simp
  rw [neg_add, ← Finset.sum_neg_distrib]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_neg]; congr 1; field_simp

theorem exists_bound_test {φ : R3 → ℂ} (hφ : IsTest φ) :
    ∃ M, 0 ≤ M ∧ ∀ x, ‖φ x‖ ≤ M ∧ ∀ j, ‖pd j φ x‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2
  have h1 := fun j ↦
    (continuous_pd hφ j).bounded_above_of_compact_support (hasCompactSupport_pd hφ j)
  choose M₁ hM₁ using h1
  refine ⟨max 0 (max M₀ (∑ j, max 0 (M₁ j))), le_max_left _ _, fun x ↦ ⟨?_, fun j ↦ ?_⟩⟩
  · exact (hM₀ x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · refine (hM₁ j x).trans ((le_max_left _ (0 : ℝ)).trans ?_)
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    rw [max_comm]
    exact Finset.single_le_sum (f := fun j ↦ max 0 (M₁ j)) (fun j _ ↦ le_max_left _ _)
      (Finset.mem_univ j)

theorem norm_hK_le {φ : R3 → ℂ} {M : ℝ} (hM : ∀ x, ‖φ x‖ ≤ M ∧ ∀ j, ‖pd j φ x‖ ≤ M)
    (y : R3) {t : ℝ} (ht : 1 ≤ t) :
    ‖hK φ y t‖ ≤ (2 * M + 3 * ‖y‖ * M) * t ^ (-3 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hti : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have hsum : ‖∑ j, ((y j : ℝ) : ℂ) * (((t⁻¹ : ℝ) : ℂ) * pd j φ (t⁻¹ • y))‖ ≤ 3 * ‖y‖ * M := by
    calc _ ≤ ∑ j : Fin 3, ‖y‖ * M := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
          refine mul_le_mul (PiLp.norm_apply_le y j) ?_ (by positivity) (norm_nonneg _)
          calc t⁻¹ * ‖pd j φ (t⁻¹ • y)‖ ≤ 1 * M :=
                mul_le_mul hti ((hM _).2 j) (norm_nonneg _) zero_le_one
            _ = M := one_mul M
      _ = 3 * ‖y‖ * M := by simp; ring
  have h3 : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := by rw [Real.rpow_neg ht0.le]; norm_cast
  rw [hK, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), h3, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (norm_add_le _ _).trans (add_le_add ?_ hsum)
  rw [norm_mul]; simpa using mul_le_mul_of_nonneg_left (hM (t⁻¹ • y)).1 zero_le_two

theorem continuousOn_hK {φ : R3 → ℂ} (hφ : IsTest φ) (y : R3) :
    ContinuousOn (hK φ y) (Ioi 0) := by
  intro t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hφc := hφ.1.continuous
  have hpc := continuous_pd hφ
  have hof := Complex.continuous_ofReal
  refine ContinuousAt.continuousWithinAt ?_
  unfold hK
  fun_prop (disch := first | exact ht0 | exact pow_ne_zero _ ht0)

/-- `∫_{t > 1} hK φ y t dt = φ y`. -/
theorem integral_hK {φ : R3 → ℂ} (hφ : IsTest φ) (y : R3) :
    ∫ t in Ioi (1 : ℝ), hK φ y t = φ y := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_test hφ
  set g : ℝ → ℂ := fun t ↦ (((t ^ 2)⁻¹ : ℝ) : ℂ) * φ (t⁻¹ • y) with hg
  have hint : IntegrableOn (fun t ↦ -hK φ y t) (Ioi 1) := by
    refine Integrable.neg ?_
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1)
      one_pos).const_mul (2 * M + 3 * ‖y‖ * M)) ?_ ?_
    · exact ((continuousOn_hK hφ y).mono fun t ht ↦ lt_trans one_pos ht).aestronglyMeasurable
        measurableSet_Ioi
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦
        norm_hK_le hM y (le_of_lt ht))
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ * M) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).mul_const M
    refine squeeze_zero_norm' (Eventually.of_forall ?_) h0 |>.congr' (Eventually.of_forall
      fun _ ↦ rfl)
    intro t
    rw [hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM _).1 (by positivity)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    ((hasDerivAt_scaledTest hφ y one_pos).continuousAt.continuousWithinAt)
    (fun t ht ↦ hasDerivAt_scaledTest hφ y (lt_trans one_pos ht)) hint hlim
  rw [integral_neg, neg_eq_iff_eq_neg] at hftc
  rw [hftc]; simp

theorem hK_eq {φ : R3 → ℂ} (hφ : IsTest φ) (y : R3) (t : ℝ) :
    hK φ y t = (((t ^ 3)⁻¹ : ℝ) : ℂ) * (2 * φ (t⁻¹ • y) +
      ∑ j, ((y j : ℝ) : ℂ) * pd j (fun z ↦ φ (t⁻¹ • z)) y) := by
  simp only [hK, pd_scale' (hφ.1.differentiable (by simp)), Complex.ofReal_inv]

/-- For each `t > 0`, the `x`-integral of the ray integrand is the `y`-integral of `Wₖ hK`. -/
theorem integral_ray_eq (hWi : ∀ j, Integrable (W j) volume)
    (hc : ∀ φ, IsTest φ → ∀ j k, ∫ x, W k x * pd j φ x = ∫ x, W j x * pd k φ x)
    {φ : R3 → ℂ} (hφ : IsTest φ) (k : Fin 3) {t : ℝ} (ht : 0 < t) :
    ∫ x, (∑ j, W j (t • x) * ((x j : ℝ) : ℂ)) * pd k φ x = ∫ y, W k y * hK φ y t := by
  have hφt := isTest_scale hφ ht.ne'
  rw [integral_rescale hWi hφ k ht, curl_step hWi hc hφt k]
  have hpt : ∀ y, W k y * hK φ y t = (((t ^ 3)⁻¹ : ℝ) : ℂ) * (2 * (W k y * φ (t⁻¹ • y)) +
      ∑ j, W k y * (((y j : ℝ) : ℂ) * pd j (fun z ↦ φ (t⁻¹ • z)) y)) := by
    intro y; rw [hK_eq hφ, ← Finset.mul_sum]; ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_add
    ((integrable_mul_cont (hWi k) hφt.1.continuous hφt.2).const_mul 2)
    (integrable_finsetSum _ fun j _ ↦ integrable_mul_cont (hWi k)
      (continuous_coord_mul_pd hφt j j) (hasCompactSupport_coord_mul_pd hφt j j)),
    integral_const_mul, integral_finsetSum _ fun j _ ↦ integrable_mul_cont (hWi k)
      (continuous_coord_mul_pd hφt j j) (hasCompactSupport_coord_mul_pd hφt j j)]
  ring

theorem norm_le_of_W_ne {R : ℝ} {f : R3 → ℂ} (hs : ∀ x, x ∉ closedBall (0 : R3) R → f x = 0)
    {y : R3} (hy : f y ≠ 0) : ‖y‖ ≤ R := by
  by_contra h; exact hy (hs y (by simpa using h))

/-- **The Poincaré lemma (radial form).** `∫ ψ ∂ₖφ = -∫ Wₖ φ` for the radial potential `ψ` of a
bounded curl-free field `W` supported in `closedBall 0 R`. -/
theorem integral_radPot_mul_pd (hR : 0 ≤ R) (hm : ∀ j, StronglyMeasurable (W j))
    (hWi : ∀ j, Integrable (W j) volume)
    (hs : ∀ j x, x ∉ closedBall (0 : R3) R → W j x = 0)
    (hc : ∀ φ, IsTest φ → ∀ j k, ∫ x, W k x * pd j φ x = ∫ x, W j x * pd k φ x)
    {φ : R3 → ℂ} (hφ : IsTest φ) (k : Fin 3) :
    ∫ x, radPot W x * pd k φ x = -∫ x, W k x * φ x := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_test hφ
  have hφc := hφ.1.continuous
  have hpc := continuous_pd hφ
  have hof := Complex.continuous_ofReal
  set Fx : R3 → ℝ → ℂ := fun x t ↦ (∑ j, W j (t • x) * ((x j : ℝ) : ℂ)) * pd k φ x with hFx
  have hFm : Measurable (Function.uncurry Fx) := by
    refine Measurable.mul (Finset.measurable_sum _ fun j _ ↦ ?_)
      ((hpc k).measurable.comp measurable_fst)
    exact ((hm j).measurable.comp (measurable_snd.smul measurable_fst)).mul
      (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        continuous_fst)).measurable
  -- Fubini for the ray integrand
  have hFi : Integrable (Function.uncurry Fx) (volume.prod (volume.restrict (Ioi (1 : ℝ)))) := by
    refine (integrable_prod_iff' hFm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
      have ht0 : t ≠ 0 := (lt_trans one_pos ht).ne'
      have : (fun x ↦ Function.uncurry Fx (x, t)) = fun x ↦
          ∑ j, W j (t • x) * (((x j : ℝ) : ℂ) * pd k φ x) := by
        funext x; simp only [Function.uncurry_apply_pair, hFx, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [this]
      exact integrable_finsetSum _ fun j _ ↦ integrable_mul_cont ((hWi j).comp_smul ht0)
        (continuous_coord_mul_pd hφ j k) (hasCompactSupport_coord_mul_pd hφ j k)
    · set C := R * M * ∑ j, ∫ y, ‖W j y‖ with hC
      refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1)
        one_pos).const_mul C) ?_ ?_
      · exact (StronglyMeasurable.integral_prod_left (μ := volume)
          (f := fun x t ↦ ‖Function.uncurry Fx (x, t)‖)
          (hFm.norm.stronglyMeasurable)).aestronglyMeasurable
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
      have ht0 : 0 < t := lt_trans one_pos ht
      have hpt : ∀ x, ‖Function.uncurry Fx (x, t)‖ ≤
          ∑ j, (R * M * t⁻¹) * ‖W j (t • x)‖ := by
        intro x
        simp only [Function.uncurry_apply_pair, hFx, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        by_cases hW : W j (t • x) = 0
        · simp [hW]
        have hy := norm_le_of_W_ne (hs j) hW
        rw [norm_smul, Real.norm_of_nonneg ht0.le] at hy
        have hx : ‖x‖ ≤ R * t⁻¹ := by
          rw [le_mul_inv_iff₀ ht0]; linarith
        rw [norm_mul, norm_mul, Complex.norm_real]
        calc ‖W j (t • x)‖ * ‖x j‖ * ‖pd k φ x‖ ≤ ‖W j (t • x)‖ * (R * t⁻¹) * M := by
              gcongr
              · exact (PiLp.norm_apply_le x j).trans hx
              · exact (hM x).2 k
          _ = R * M * t⁻¹ * ‖W j (t • x)‖ := by ring
      have hint : ∀ j, Integrable (fun x ↦ ‖W j (t • x)‖) volume :=
        fun j ↦ ((hWi j).comp_smul ht0.ne').norm
      rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg _)]
      refine (integral_mono_of_nonneg (Eventually.of_forall fun x ↦ norm_nonneg _)
        (integrable_finsetSum _ fun j _ ↦ (hint j).const_mul _) (Eventually.of_forall hpt)).trans
        (le_of_eq ?_)
      rw [integral_finsetSum _ fun j _ ↦ (hint j).const_mul _]
      simp_rw [integral_const_mul]
      have hcs : ∀ j, ∫ x, ‖W j (t • x)‖ = (t ^ 3)⁻¹ * ∫ y, ‖W j y‖ := by
        intro j
        rw [Measure.integral_comp_smul volume (fun y ↦ ‖W j y‖) t, finrank_euclideanSpace_fin,
          smul_eq_mul, abs_of_pos (by positivity)]
      simp_rw [hcs, hC, Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h4 : t ^ (-4 : ℝ) = t⁻¹ * (t ^ 3)⁻¹ := by
        rw [Real.rpow_neg ht0.le]; norm_cast; rw [← mul_inv]; ring
      rw [h4]; ring
  -- Fubini for the `t`-density
  set G : ℝ → R3 → ℂ := fun t y ↦ W k y * hK φ y t with hG
  have hGi : Integrable (Function.uncurry G) ((volume.restrict (Ioi (1 : ℝ))).prod volume) := by
    have hGm : Measurable (Function.uncurry G) := by
      have hpcm := fun j ↦ (hpc j).measurable
      simp only [hG, hK]
      refine ((hm k).measurable.comp measurable_snd).mul ?_
      fun_prop
    refine Integrable.mono' (((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1)
      one_pos).const_mul (2 * M + 3 * R * M)).mul_prod (hWi k).norm)
      hGm.aestronglyMeasurable ?_
    have e : (volume.restrict (Ioi (1 : ℝ))).prod (volume : Measure R3) =
        (volume.prod volume).restrict (Ioi (1 : ℝ) ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [e]
    refine (ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)).2
      (Eventually.of_forall fun z hz ↦ ?_)
    obtain ⟨t, y⟩ := z
    have ht : 1 < t := hz.1
    simp only [Function.uncurry_apply_pair, hG, norm_mul]
    by_cases hW : W k y = 0
    · simp only [hW, norm_zero, zero_mul, mul_zero]; rfl
    have hy := norm_le_of_W_ne (hs k) hW
    have h1 := norm_hK_le hM y ht.le
    have h2 : (2 * M + 3 * ‖y‖ * M) * t ^ (-3 : ℝ) ≤ (2 * M + 3 * R * M) * t ^ (-3 : ℝ) := by
      gcongr
    calc ‖W k y‖ * ‖hK φ y t‖ ≤ ‖W k y‖ * ((2 * M + 3 * R * M) * t ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)
      _ = _ := by ring
  -- assemble
  have hstep1 : ∀ x, radPot W x * pd k φ x = -∫ t in Ioi (1 : ℝ), Fx x t := by
    intro x
    rw [radPot, neg_mul, ← integral_mul_const]
  simp_rw [hstep1]
  rw [integral_neg, integral_integral_swap hFi, neg_inj]
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
    integral_ray_eq hWi hc hφ k (lt_trans one_pos ht)]
  rw [integral_integral_swap hGi]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [hG]
  rw [integral_const_mul, integral_hK hφ]

end Weak

section Headline

theorem integrable_of_bdd {R a : ℝ} {f : R3 → ℂ} (hm : StronglyMeasurable f)
    (hb : ∀ x, ‖f x‖ ≤ a) (hs : ∀ x, x ∉ closedBall (0 : R3) R → f x = 0) :
    Integrable f volume := by
  have h : f = (closedBall (0 : R3) R).indicator f := by
    funext x
    by_cases hx : x ∈ closedBall (0 : R3) R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hs x hx]
  rw [h]
  exact (Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne hm.aestronglyMeasurable
    (Eventually.of_forall hb)).integrable_indicator measurableSet_closedBall

/-- **Poincaré lemma, KU (2014) §3, `n = 3`.** If `A₁, A₂` are bounded, measurable, vanish off
`closedBall 0 R` and `curl A₁ = curl A₂` as distributions, then `A₁ - A₂ = ∇ψ` weakly for a
bounded measurable `ψ` that vanishes off `closedBall 0 R`. -/
theorem exists_gradient_of_curlEqDistr {R a : ℝ} (hR : 0 ≤ R) {A₁ A₂ : Fin 3 → R3 → ℂ}
    (hm₁ : ∀ j, StronglyMeasurable (A₁ j)) (hm₂ : ∀ j, StronglyMeasurable (A₂ j))
    (hb₁ : ∀ j x, ‖A₁ j x‖ ≤ a) (hb₂ : ∀ j x, ‖A₂ j x‖ ≤ a)
    (hs₁ : ∀ j x, x ∉ closedBall (0 : R3) R → A₁ j x = 0)
    (hs₂ : ∀ j x, x ∉ closedBall (0 : R3) R → A₂ j x = 0)
    (hcurl : CurlEqDistr A₁ A₂) :
    ∃ ψ : R3 → ℂ, StronglyMeasurable ψ ∧ (∀ x, ‖ψ x‖ ≤ 3 * (2 * a) * R) ∧
      (∀ x, R < ‖x‖ → ψ x = 0) ∧
      ∀ φ, IsTest φ → ∀ k, ∫ x, ψ x * pd k φ x = -∫ x, (A₁ k x - A₂ k x) * φ x := by
  set W : Fin 3 → R3 → ℂ := fun j x ↦ A₁ j x - A₂ j x with hW
  have hm : ∀ j, StronglyMeasurable (W j) := fun j ↦ (hm₁ j).sub (hm₂ j)
  have hb : ∀ j x, ‖W j x‖ ≤ 2 * a := fun j x ↦
    (norm_sub_le _ _).trans (by linarith [hb₁ j x, hb₂ j x])
  have hs : ∀ j x, x ∉ closedBall (0 : R3) R → W j x = 0 := fun j x hx ↦ by
    simp [hW, hs₁ j x hx, hs₂ j x hx]
  have hWi : ∀ j, Integrable (W j) volume := fun j ↦ integrable_of_bdd (hm j) (hb j) (hs j)
  exact ⟨radPot W, stronglyMeasurable_radPot hm, norm_radPot_le hR hb hs,
    fun x hx ↦ radPot_eq_zero hs hx,
    fun φ hφ k ↦ integral_radPot_mul_pd hR hm hWi hs (fun φ hφ j k ↦ hcurl φ hφ j k) hφ k⟩

end Headline

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D
