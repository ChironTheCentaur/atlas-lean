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
* `integral_radPot_mul_pd` (headline): `∫ ψ ∂ₖφ = -∫ Wₖ φ` for every test function `φ`.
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
  · simp [radPot]; positivity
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
  have h1 := fun j ↦ (continuous_pd hφ j).bounded_above_of_compact_support (hasCompactSupport_pd hφ j)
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

end Weak

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D
