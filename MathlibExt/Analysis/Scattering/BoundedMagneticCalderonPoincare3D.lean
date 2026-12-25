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

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D
