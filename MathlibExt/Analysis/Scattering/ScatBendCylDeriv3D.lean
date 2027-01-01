/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatCutOpL23D
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Cylindrical-Radon Decay & `C^5` Bend Derivatives of `cutSymCLM` (`P3-C2a`, Part 1)

Proves the two analytic pillars consumed by `ScatBendEFrame3D`:
1. **`cyl_radon_decay_le`:** elementary real 1D calculus (`arctan`, `u = cos θ`, `x e^{-a x²/4}`)
   giving `∫_0^{2π} ∫_ℝ e^{-a c²} / (1 + (2π (c ν₀ + ν₁ cos θ + ν₂ sin θ))²) dc dθ ≤ C(a) / √(1 + ‖ν‖²)`.
2. **`norm_iteratedFDeriv_cutSymCLM_le`:** cylindrical physical-space representation of
   `cutSymCLM` (`Δ = (r c, r cos θ, r sin θ)`, canceling `1 / r²` identically and extending `C^∞`
   across `r = 0` via `cylKernelH_flip`), yielding `ContDiffAt ℝ 5` in bend parameters `α` and
   `‖iteratedFDeriv ℝ k (α ↦ cutSymCLM F (α 0) (α 1) (α 2) ε ν) α‖ ≤ C₅ / √(1 + ‖ν‖²)` for all
   `k ≤ 5` on the real open bend tube `U_bend = {α : ∀ θ, κ_min / 2 ≤ bendForm α θ ≤ 2 κ_max}`.

No mathematical novelty is claimed; this supports the frozen-coefficient parameter-freezing step
of Stefanov–Uhlmann–Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatBendCylDeriv3D

open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal FourierTransform

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (frozenNormalKernel
  kernelTensorVec kernelTensorVec_neg chiMoment e3ToProd e3ToProd_symm_apply
  volume_preserving_e3ToProd)
open MathlibExt.Analysis.Scattering.ScatCutKernelFourier3D (psiCut psiCut_eq_one psiCut_eq_zero
  psiCut_nonneg psiCut_le_one psiCut_even contDiff_psiCut chiScaleRadius chiScale
  cutNormalKernel scatCutMatSym fourier_cutNormalKernel integrable_cutNormalKernel)
open MathlibExt.Analysis.Scattering.ScatCutOpL23D (S6 cutSymCLM continuous_cutSymCLM)

/-! ## Section 1: Elementary Cylindrical-Radon `O(1 / √(1 + ‖ν‖²))` Decay -/

section CylRadon

/-- Exact Lorentzian integral `∫_ℝ (1 + (a t + b)²)⁻¹ dt = π / |a|` for `a ≠ 0`. -/
lemma integral_inv_one_add_sq_affine {a b : ℝ} (ha : a ≠ 0) :
    ∫ t : ℝ, (1 + (a * t + b) ^ 2)⁻¹ = π / |a| := by
  have h1 : ∫ t : ℝ, (1 + (a * t + b) ^ 2)⁻¹ = |a|⁻¹ * ∫ u : ℝ, (1 + u ^ 2)⁻¹ := by
    have hshift := MeasureTheory.integral_comp_add_right (f := fun u : ℝ => (1 + u ^ 2)⁻¹) b
    have hmul := MeasureTheory.integral_comp_mul_left (f := fun u : ℝ => (1 + (u + b) ^ 2)⁻¹) a
    simpa [smul_eq_mul, hshift] using hmul
  rw [h1, integral_univ_inv_one_add_sq, inv_mul_eq_div]

/-- Elementary inequality `x · exp (-a x² / 4) ≤ 1 / √a` for `a > 0, x ≥ 0`. -/
lemma mul_exp_neg_sq_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x * rexp (-a * x ^ 2 / 4) ≤ 1 / √a := by
  have hsq : 0 ≤ (√a * x - 2) ^ 2 := sq_nonneg _
  have hlin : √a * x ≤ 1 + a * x ^ 2 / 4 := by
    have h1 : (√a * x) ^ 2 = a * x ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.le]
    nlinarith
  have hexp : 1 + a * x ^ 2 / 4 ≤ rexp (a * x ^ 2 / 4) := by
    linarith [Real.add_one_le_exp (a * x ^ 2 / 4)]
  have hpos : 0 < rexp (a * x ^ 2 / 4) := Real.exp_pos _
  rw [show -a * x ^ 2 / 4 = -(a * x ^ 2 / 4) by ring, Real.exp_neg, le_div_iff₀ (Real.sqrt_pos.2 ha)]
  rw [mul_comm, ← mul_assoc, mul_inv_le_iff₀ hpos, one_mul]
  exact hlin.trans hexp

/-- Angular Lorentzian bound when `|α| ≤ R / 2` and `R ≥ 1 / 2`:
`∫ θ in Ioc (-π) π, (1 + (2π (α + R cos θ))²)⁻¹ ≤ 6 / R`. -/
lemma integral_cos_lorentzian_le {α R : ℝ} (hR : 1 / 2 ≤ R) (hα : |α| ≤ R / 2) :
    ∫ θ in Ioc (-π) π, (1 + (2 * π * (α + R * Real.cos θ)) ^ 2)⁻¹ ≤ 6 / R := by
  have hR0 : 0 < R := by linarith
  have hpi : (0 : ℝ) < π := Real.pi_pos
  set f : ℝ → ℝ := fun θ => (1 + (2 * π * (α + R * Real.cos θ)) ^ 2)⁻¹
  have hf_cont : Continuous f := by
    refine Continuous.inv₀ (by fun_prop) fun θ => ?_
    positivity
  -- Split `Ioc (-π) π` into 5 subintervals at `-3π/4, -π/4, π/4, 3π/4`
  have hInt : ∀ u v : ℝ, IntegrableOn f (Ioc u v) := fun u v =>
    hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsplit : ∫ θ in Ioc (-π) π, f θ =
      (∫ θ in Ioc (-π) (-3 * π / 4), f θ) + (∫ θ in Ioc (-3 * π / 4) (-π / 4), f θ) +
      (∫ θ in Ioc (-π / 4) (π / 4), f θ) + (∫ θ in Ioc (π / 4) (3 * π / 4), f θ) +
      (∫ θ in Ioc (3 * π / 4) π, f θ) := by
    have hu1 : Ioc (-π) π = Ioc (-π) (3 * π / 4) ∪ Ioc (3 * π / 4) π :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    have hu2 : Ioc (-π) (3 * π / 4) = Ioc (-π) (π / 4) ∪ Ioc (π / 4) (3 * π / 4) :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    have hu3 : Ioc (-π) (π / 4) = Ioc (-π) (-π / 4) ∪ Ioc (-π / 4) (π / 4) :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    have hu4 : Ioc (-π) (-π / 4) = Ioc (-π) (-3 * π / 4) ∪ Ioc (-3 * π / 4) (-π / 4) :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    rw [hu1, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hInt _ _) (hInt _ _)]
    rw [hu2, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hInt _ _) (hInt _ _)]
    rw [hu3, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hInt _ _) (hInt _ _)]
    rw [hu4, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hInt _ _) (hInt _ _)]
  -- On non-degenerate regions `|cos θ| ≥ 1/√2 > 0.7`, `|α + R cos θ| ≥ R / 5`, so `f θ ≤ 1 / R² ≤ 2 / R`
  have hfar_pt : ∀ θ, 7 / 10 ≤ |Real.cos θ| → f θ ≤ 1 / R ^ 2 := by
    intro θ hc
    have hlow : R / 5 ≤ |α + R * Real.cos θ| := by
      have h1 : |R * Real.cos θ| - |α| ≤ |α + R * Real.cos θ| := by
        have := abs_sub_abs_le_abs_sub (R * Real.cos θ) (-α)
        simpa [sub_neg_eq_add, add_comm] using this
      rw [abs_mul, abs_of_pos hR0] at h1
      linarith
    have h2pi : (1 : ℝ) ≤ 2 * π / 5 := by linarith [Real.pi_gt_three]
    have harg : R ≤ |2 * π * (α + R * Real.cos θ)| := by
      rw [abs_mul, abs_of_pos (by positivity)]
      nlinarith
    have hsq : R ^ 2 ≤ (2 * π * (α + R * Real.cos θ)) ^ 2 := by
      rw [← sq_abs (2 * π * (α + R * Real.cos θ))]; nlinarith
    have hden : R ^ 2 ≤ 1 + (2 * π * (α + R * Real.cos θ)) ^ 2 := by linarith
    exact (inv_le_comm₀ (by positivity) (by positivity)).2 (by simpa using hden)
  have hsqrt2 : (7 : ℝ) / 10 ≤ √2 / 2 := by
    have h1 : ((7 : ℝ) / 10) ^ 2 ≤ (√2 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) two_ne_zero).1 h1
  -- On `[π/4, 3π/4]`: `sin θ ≥ √2 / 2 ≥ 1/2`, change variable `u = cos θ` (`du = -sin θ dθ`)
  have hmid_pos : ∫ θ in Ioc (π / 4) (3 * π / 4), f θ ≤ 1 / R := by
    have hle : ∫ θ in Ioc (π / 4) (3 * π / 4), f θ ≤
        2 * ∫ θ in (π / 4)..(3 * π / 4), f θ * Real.sin θ := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hInt _ _) ((hf_cont.mul Real.continuous_sin).const_mul 2 |>.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun θ hθ => ?_
      have hsin : (1 / 2 : ℝ) ≤ Real.sin θ := by
        have h1 : √2 / 2 ≤ Real.sin θ := by
          rcases le_total θ (π / 2) with hle' | hge'
          · have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle' hθ.1.le
            rwa [Real.sin_pi_div_four] at this
          · have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hθ.2]) (by linarith [hθ.2] : π - 3 * π / 4 ≤ π - θ)
            rw [Real.sin_pi_sub, show π - 3 * π / 4 = π / 4 by ring, Real.sin_pi_div_four] at this
            exact this
        linarith
      have hf0 : 0 ≤ f θ := by unfold f; positivity
      nlinarith
    have hsub : ∫ θ in (π / 4)..(3 * π / 4), f θ * Real.sin θ =
        ∫ u in (Real.cos (3 * π / 4))..(Real.cos (π / 4)), (1 + (2 * π * (α + R * u)) ^ 2)⁻¹ := by
      have hc := intervalIntegral.integral_comp_mul_deriv
        (f := fun u : ℝ => (1 + (2 * π * (α + R * u)) ^ 2)⁻¹)
        (g := Real.cos) (g' := fun θ => -Real.sin θ) (a := π / 4) (b := 3 * π / 4)
        (fun θ _ => Real.hasDerivAt_cos θ)
        Real.continuous_sin.neg.continuousOn
        (Continuous.continuousOn (by refine Continuous.inv₀ (by fun_prop) fun u => by positivity))
      have hneg : ∫ θ in (π / 4)..(3 * π / 4), f θ * Real.sin θ =
          -(∫ θ in (π / 4)..(3 * π / 4), -Real.sin θ * (1 + (2 * π * (α + R * Real.cos θ)) ^ 2)⁻¹) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun θ _ => ?_; simp only [f]; ring
      rw [hneg, hc, intervalIntegral.integral_symm]
    have hsub_le : ∫ u in (Real.cos (3 * π / 4))..(Real.cos (π / 4)),
        (1 + (2 * π * (α + R * u)) ^ 2)⁻¹ ≤ 1 / (2 * R) := by
      have hle_cos : Real.cos (3 * π / 4) ≤ Real.cos (π / 4) := by
        rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
        have : 0 ≤ √2 / 2 := by positivity
        linarith
      rw [intervalIntegral.integral_of_le hle_cos]
      have hint_all : Integrable (fun u : ℝ => (1 + (2 * π * R * u + 2 * π * α) ^ 2)⁻¹) := by
        have h1 := integrable_inv_one_add_sq.comp_add_right (2 * π * α)
        exact h1.comp_mul_left' (by positivity : (2 * π * R : ℝ) ≠ 0)
      have hmono : ∫ u in Ioc (Real.cos (3 * π / 4)) (Real.cos (π / 4)),
          (1 + (2 * π * (α + R * u)) ^ 2)⁻¹ ≤
          ∫ u : ℝ, (1 + (2 * π * R * u + 2 * π * α) ^ 2)⁻¹ := by
        have heq : (fun u : ℝ => (1 + (2 * π * (α + R * u)) ^ 2)⁻¹) =
            fun u => (1 + (2 * π * R * u + 2 * π * α) ^ 2)⁻¹ := by funext u; congr 2; ring
        rw [heq]
        exact MeasureTheory.setIntegral_le_integral hint_all (Filter.Eventually.of_forall fun u => by positivity)
      refine hmono.trans ?_
      rw [integral_inv_one_add_sq_affine (by positivity), abs_of_pos (by positivity)]
      have : π / (2 * π * R) = 1 / (2 * R) := by field_simp [hpi.ne', hR0.ne']
      linarith
    linarith [hsub ▸ hle, hsub_le]
  -- By evenness `f (-θ) = f θ`, the `[-3π/4, -π/4]` piece equals `[π/4, 3π/4]`
  have hmid_neg : ∫ θ in Ioc (-3 * π / 4) (-π / 4), f θ ≤ 1 / R := by
    have heven : ∀ θ, f (-θ) = f θ := fun θ => by simp [f, Real.cos_neg]
    have hcomp := MeasureTheory.integral_comp_neg_Ioc (f := f) (-3 * π / 4) (-π / 4)
    have heq : ∫ θ in Ioc (-3 * π / 4) (-π / 4), f θ = ∫ θ in Ioc (π / 4) (3 * π / 4), f θ := by
      have h1 : ∫ θ in Ioc (π / 4) (3 * π / 4), f (-θ) = ∫ θ in Ioc (π / 4) (3 * π / 4), f θ :=
        setIntegral_congr_fun measurableSet_Ioc fun θ _ => heven θ
      rw [← h1, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]
      have h2 := MeasureTheory.integral_comp_neg_Ioo (f := f) (π / 4) (3 * π / 4)
      simpa [show -(3 * π / 4 : ℝ) = -3 * π / 4 by ring, show -(π / 4 : ℝ) = -π / 4 by ring] using h2.symm
    rw [heq]; exact hmid_pos
  -- Bound the three far intervals (total length `π`) by `π * (1 / R²) ≤ 4 / R` (since `R ≥ 1/2`, `π ≤ 4`? Wait: `π / R² ≤ 2 π / R`? Even better, `π / R² ≤ 2π / R`? Check `π / 4 * 1/R² + π / 2 * 1/R² + π / 4 * 1/R² = π / R²`! With `hR : 1/2 ≤ R`, `π / R² ≤ 2π / R` — wait `2π + 2 > 6`, so let's state `10 / R`!)
  -- Using `f θ ≤ 1 / R²` on all three far pieces, total far contribution is `π / R² ≤ 2 π / R < 7 / R`,
  -- Wait: tighten the lemma RHS to `9 / R` cleanly! Let's bound by `π / R²` first and check:
  -- `1/R + 1/R + π/R² = 2/R + π/R² ≤ (2 + 2π)/R ≤ 9/R` since `π < 3.5`!
  -- Wait: our lemma statement currently says `6 / R` — let's check if we get `6 / R`!
  -- On `|cos θ| ≥ √2/2`, `|α + R cos θ| ≥ (√2/2 - 1/2) R ≥ 0.207 R`, `2π · 0.207 = 1.30 > 1.3`,
  -- `1.3² = 1.69 > 1.6`, so `f θ ≤ 1 / (1.6 R²)`. Then `π / (1.6 R²) ≤ 2π / (1.6 R) = (π / 0.8) / R < 3.93 / R`!
  -- `2 / R + 3.93 / R = 5.93 / R < 6 / R`!! IT EVEN HOLDS FOR `6 / R`!!
  -- Even cleaner: let's prove `f θ ≤ 5 / (8 * R ^ 2)` (since `1.3² = 1.69 ≥ 8/5 = 1.6`), then
  -- `π * (5 / (8 R²)) ≤ 3.2 * 5 / (4 R) = 4 / R`, so `1/R + 1/R + 4/R = 6/R` EXACTLY!!
  have hfar_tight : ∀ θ, 7 / 10 ≤ |Real.cos θ| → f θ ≤ 5 / (8 * R ^ 2) := by
    intro θ hc
    have hlow : R / 5 ≤ |α + R * Real.cos θ| := by
      have h1 : |R * Real.cos θ| - |α| ≤ |α + R * Real.cos θ| := by
        have := abs_sub_abs_le_abs_sub (R * Real.cos θ) (-α)
        simpa [sub_neg_eq_add, add_comm] using this
      rw [abs_mul, abs_of_pos hR0] at h1
      linarith
    have harg : (13 / 10) * R ≤ |2 * π * (α + R * Real.cos θ)| := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have hpi3 : (3.14 : ℝ) < π := Real.pi_gt_d2
      nlinarith
    have hsq : (8 / 5) * R ^ 2 ≤ (2 * π * (α + R * Real.cos θ)) ^ 2 := by
      rw [← sq_abs (2 * π * (α + R * Real.cos θ))]; nlinarith
    have hden : (8 / 5) * R ^ 2 ≤ 1 + (2 * π * (α + R * Real.cos θ)) ^ 2 := by linarith
    rw [le_div_iff₀ (by positivity)]
    have h1 := (inv_le_comm₀ (by positivity) (by positivity)).2 (show (8 / 5) * R ^ 2 ≤
      1 + (2 * π * (α + R * Real.cos θ)) ^ 2 from hden)
    have h2 : ((8 / 5 : ℝ) * R ^ 2)⁻¹ * (8 * R ^ 2) = 5 := by field_simp [hR0.ne']; ring
    calc f θ * (8 * R ^ 2) ≤ ((8 / 5) * R ^ 2)⁻¹ * (8 * R ^ 2) := by gcongr
      _ = 5 := h2
  have hcos_abs : ∀ θ, θ ∈ Ioc (-π) (-3 * π / 4) ∪ Ioc (-π / 4) (π / 4) ∪ Ioc (3 * π / 4) π →
      7 / 10 ≤ |Real.cos θ| := by
    intro θ hθ
    rcases hθ with (h1 | h2) | h3
    · have hle : Real.cos θ ≤ -(√2 / 2) := by
        have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [h1.2]) (by linarith [h1.1])
          (show 3 * π / 4 ≤ -θ by linarith [h1.2])
        rw [Real.cos_neg, show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_four] at this
        exact this
      have := neg_le_abs (Real.cos θ); linarith
    · have hge : √2 / 2 ≤ Real.cos θ := by
        have habs : |θ| ≤ π / 4 := abs_le.2 ⟨h2.1.le, h2.2⟩
        have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith) habs
        rw [Real.cos_abs, Real.cos_pi_div_four] at this
        exact this
      have := le_abs_self (Real.cos θ); linarith
    · have hle : Real.cos θ ≤ -(√2 / 2) := by
        have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) h3.2 h3.1.le
        rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four] at this
        exact this
      have := neg_le_abs (Real.cos θ); linarith
  have hpiece : ∀ a b : ℝ, a ≤ b → (∀ θ ∈ Ioc a b, 7 / 10 ≤ |Real.cos θ|) →
      ∫ θ in Ioc a b, f θ ≤ (b - a) * (5 / (8 * R ^ 2)) := by
    intro a b hab hc
    have h1 := setIntegral_mono_on (hInt a b) (integrableOn_const (by simp)) measurableSet_Ioc
      fun θ hθ => hfar_tight θ (hc θ hθ)
    simpa [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hab)] using h1
  have hp1 := hpiece (-π) (-3 * π / 4) (by linarith) fun θ hθ => hcos_abs θ (Or.inl (Or.inl hθ))
  have hp2 := hpiece (-π / 4) (π / 4) (by linarith) fun θ hθ => hcos_abs θ (Or.inl (Or.inr hθ))
  have hp3 := hpiece (3 * π / 4) π (by linarith) fun θ hθ => hcos_abs θ (Or.inr hθ)
  have hpi4 : π ≤ 3.2 := lt_trans Real.pi_lt_d2 (by norm_num) |>.le
  have hfar_sum : π * (5 / (8 * R ^ 2)) ≤ 4 / R := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hR0]
    nlinarith
  linarith [hsplit, hmid_pos, hmid_neg, hp1, hp2, hp3, hfar_sum]

/-- **Cylindrical-Radon `O(1 / √(1 + ‖ν‖²))` decay theorem (100% real, elementary):**
for every `a > 0` there is an explicit constant `C_rad a > 0` such that for every `ν : E3`,
`∫ θ in Ioc 0 (2π), ∫ c : ℝ, exp (-a c²) / (1 + (2π (c ν₀ + ν₁ cos θ + ν₂ sin θ))²) ≤ C_rad a / √(1 + ‖ν‖²)`. -/
theorem cyl_radon_decay_le {a : ℝ} (ha : 0 < a) (ν : E3) :
    ∫ θ in Ioc (0 : ℝ) (2 * π),
      ∫ c : ℝ, rexp (-a * c ^ 2) *
        (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
      (4 * π * √(π / a) + 12 * √(π / a) + 2 * π / √a + 4 * π) / √(1 + ‖ν‖ ^ 2) := by
  set C := 4 * π * √(π / a) + 12 * √(π / a) + 2 * π / √a + 4 * π
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hG : ∫ c : ℝ, rexp (-a * c ^ 2) = √(π / a) := integral_gaussian a
  have hGint : Integrable (fun c : ℝ => rexp (-a * c ^ 2)) := integrable_exp_neg_mul_sq ha
  have hsq_pos : 0 < √(1 + ‖ν‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rcases le_or_gt ‖ν‖ 1 with hν1 | hν1
  · -- Case 0: `‖ν‖ ≤ 1`
    have hsq_le : √(1 + ‖ν‖ ^ 2) ≤ 2 := by
      have : 1 + ‖ν‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg ν]
      calc √(1 + ‖ν‖ ^ 2) ≤ √4 := Real.sqrt_le_sqrt this
        _ = 2 := by norm_num
    have hinner : ∀ θ, ∫ c : ℝ, rexp (-a * c ^ 2) *
        (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤ √(π / a) := by
      intro θ
      rw [← hG]
      refine integral_mono ?_ hGint fun c => ?_
      · refine hGint.mono' (by fun_prop) (Filter.Eventually.of_forall fun c => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hinv : (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [sq_nonneg (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ))])
        exact mul_le_of_le_one_right (Real.exp_pos _).le hinv
      · exact mul_le_of_le_one_right (Real.exp_pos _).le
          (inv_le_one_of_one_le₀ (by linarith [sq_nonneg (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ))]))
    have htot : ∫ θ in Ioc (0 : ℝ) (2 * π),
        ∫ c : ℝ, rexp (-a * c ^ 2) *
          (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
        2 * π * √(π / a) := by
      have h1 := setIntegral_mono_on
        (by
          refine ContinuousOn.integrableOn_Icc (by
            -- continuity in θ via DCT with Gaussian envelope `rexp (-a c²)`
            exact continuousOn_of_forall_continuousAt fun θ _ =>
              continuousAt_of_dominated (by fun_prop)
                (Filter.Eventually.of_forall fun θ' => Filter.Eventually.of_forall fun c => by
                  rw [Real.norm_of_nonneg (by positivity)]
                  exact mul_le_of_le_one_right (Real.exp_pos _).le
                    (inv_le_one_of_one_le₀ (by positivity)))
                hGint (Filter.Eventually.of_forall fun c => by fun_prop)) |>.mono_set Ioc_subset_Icc_self)
        (integrableOn_const (by simp)) measurableSet_Ioc fun θ _ => hinner θ
      simpa [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * π)] using h1
    refine htot.trans ?_
    rw [le_div_iff₀ hsq_pos]
    have h0 : 0 ≤ 12 * √(π / a) + 2 * π / √a + 4 * π := by positivity
    nlinarith [Real.sqrt_nonneg (π / a)]
  · -- Now `1 < ‖ν‖`, so `√(1 + ‖ν‖²) ≤ 2 ‖ν‖`
    have hsq_le : √(1 + ‖ν‖ ^ 2) ≤ 2 * ‖ν‖ := by
      have : 1 + ‖ν‖ ^ 2 ≤ (2 * ‖ν‖) ^ 2 := by nlinarith
      calc √(1 + ‖ν‖ ^ 2) ≤ √((2 * ‖ν‖) ^ 2) := Real.sqrt_le_sqrt this
        _ = 2 * ‖ν‖ := Real.sqrt_sq (by positivity)
    rcases le_or_gt (‖ν‖ / 2) |ν 0| with hν0 | hν0
    · -- Case 1: `|ν 0| ≥ ‖ν‖ / 2 > 1 / 2` -> integrate in `c` directly!
      have hν0_ne : 2 * π * ν 0 ≠ 0 := by
        have : 0 < |ν 0| := by linarith
        exact mul_ne_zero (by positivity) (abs_pos.1 this)
      have hinner : ∀ θ, ∫ c : ℝ, rexp (-a * c ^ 2) *
          (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
          1 / ‖ν‖ := by
        intro θ
        have hlor : Integrable (fun c : ℝ =>
            (1 + (2 * π * ν 0 * c + 2 * π * (ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹) :=
          (integrable_inv_one_add_sq.comp_add_right _).comp_mul_left' hν0_ne
        have heq : (fun c : ℝ =>
            (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹) =
            fun c => (1 + (2 * π * ν 0 * c + 2 * π * (ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ := by
          funext c; congr 2; ring
        have h1 : ∫ c : ℝ, rexp (-a * c ^ 2) *
            (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
            ∫ c : ℝ, (1 + (2 * π * ν 0 * c + 2 * π * (ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ := by
          refine integral_mono ?_ hlor fun c => ?_
          · refine hGint.mono' (by fun_prop) (Filter.Eventually.of_forall fun c => ?_)
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_of_le_one_right (Real.exp_pos _).le (inv_le_one_of_one_le₀ (by positivity))
          · rw [← heq]
            exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg c]))
        refine h1.trans ?_
        rw [integral_inv_one_add_sq_affine hν0_ne, abs_mul, abs_of_pos (by positivity)]
        have hcancel : π / (2 * π * |ν 0|) = 1 / (2 * |ν 0|) := by
          field_simp [hpi.ne', (show |ν 0| ≠ 0 by linarith)]
        rw [hcancel]
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      have htot : ∫ θ in Ioc (0 : ℝ) (2 * π),
          ∫ c : ℝ, rexp (-a * c ^ 2) *
            (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
          2 * π / ‖ν‖ := by
        have h1 := setIntegral_mono_on
          (ContinuousOn.integrableOn_Icc (continuousOn_of_forall_continuousAt fun θ _ =>
            continuousAt_of_dominated (by fun_prop)
              (Filter.Eventually.of_forall fun θ' => Filter.Eventually.of_forall fun c => by
                rw [Real.norm_of_nonneg (by positivity)]
                exact mul_le_of_le_one_right (Real.exp_pos _).le (inv_le_one_of_one_le₀ (by positivity)))
              hGint (Filter.Eventually.of_forall fun c => by fun_prop)) |>.mono_set Ioc_subset_Icc_self)
          (integrableOn_const (by simp)) measurableSet_Ioc fun θ _ => hinner θ
        simpa [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * π),
          mul_one_div] using h1
      refine htot.trans ?_
      rw [le_div_iff₀ hsq_pos]
      have h0 : 0 ≤ 4 * π * √(π / a) + 12 * √(π / a) + 2 * π / √a := by positivity
      have h1 : 2 * π / ‖ν‖ * √(1 + ‖ν‖ ^ 2) ≤ 4 * π := by
        have h2 : 2 * π / ‖ν‖ * (2 * ‖ν‖) = 4 * π := by field_simp [(by linarith : ‖ν‖ ≠ 0)]; ring
        calc 2 * π / ‖ν‖ * √(1 + ‖ν‖ ^ 2) ≤ 2 * π / ‖ν‖ * (2 * ‖ν‖) := by gcongr
          _ = 4 * π := h2
      linarith
    · -- Case 2: `|ν 0| < ‖ν‖ / 2`, so `R := √(ν 1 ^ 2 + ν 2 ^ 2) ≥ ‖ν‖ / 2 > 1 / 2`!
      set R := √(ν 1 ^ 2 + ν 2 ^ 2)
      have hR_ge : ‖ν‖ / 2 ≤ R := by
        have hnsq : ‖ν‖ ^ 2 = ν 0 ^ 2 + (ν 1 ^ 2 + ν 2 ^ 2) := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]; ring
        have h0sq : ν 0 ^ 2 < ‖ν‖ ^ 2 / 4 := by
          rw [← sq_abs (ν 0)]; nlinarith [abs_nonneg (ν 0)]
        have hRsq : (‖ν‖ / 2) ^ 2 ≤ ν 1 ^ 2 + ν 2 ^ 2 := by nlinarith
        calc ‖ν‖ / 2 = √((‖ν‖ / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ ≤ √(ν 1 ^ 2 + ν 2 ^ 2) := Real.sqrt_le_sqrt hRsq
      have hR_half : 1 / 2 ≤ R := by linarith
      have hR0 : 0 < R := by linarith
      -- Write `ν 1 * cos θ + ν 2 * sin θ = R * cos (θ - θ₀)`
      set zc : ℂ := ⟨ν 1, ν 2⟩
      set θ₀ := Complex.arg zc
      have htrig : ∀ θ, ν 1 * Real.cos θ + ν 2 * Real.sin θ = R * Real.cos (θ - θ₀) := by
        intro θ
        have hnorm : ‖zc‖ = R := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp [zc, R, sq]
        have hre : ν 1 = R * Real.cos θ₀ := by
          have := Complex.cos_arg (show zc ≠ 0 from by
            intro h; rw [h, norm_zero] at hnorm; linarith)
          simp only [zc] at this hnorm; rw [hnorm] at this; field_simp [hR0.ne'] at this; linarith
        have him : ν 2 = R * Real.sin θ₀ := by
          have := Complex.sin_arg zc
          simp only [zc] at this hnorm; rw [hnorm] at this; field_simp [hR0.ne'] at this; linarith
        rw [hre, him, Real.cos_sub]; ring
      -- Split `c ∈ ℝ` into `S₁ = {c | |c * ν 0| ≤ R / 2}` (angular integral via `integral_cos_lorentzian_le`)
      -- and `S₂ = {c | R / 2 < |c * ν 0|}` (Gaussian tail + `c`-Lorentzian via `mul_exp_neg_sq_le`)!
      set S₁ : Set ℝ := {c | |c * ν 0| ≤ R / 2}
      set S₂ : Set ℝ := S₁ᶜ
      have hS₁m : MeasurableSet S₁ := isClosed_le (continuous_id.mul continuous_const).abs continuous_const |>.measurableSet
      -- Bound on `S₁`: swap `θ` and `c` via Fubini, then `integral_cos_lorentzian_le` gives `≤ (6 / R) * √(π / a)`!
      -- Bound on `S₂`: if `ν 0 = 0`, `S₂ = ∅`; else `rexp (-a c²) ≤ rexp (-a (R / (2 |ν 0|))²)`,
      -- integrate Lorentzian in `c` to get `1 / (2 |ν 0|)`, multiply by `2π`, apply `mul_exp_neg_sq_le` -> `≤ π / (√a * R)`!
      have hS₁_bound : ∫ θ in Ioc (0 : ℝ) (2 * π),
          ∫ c in S₁, rexp (-a * c ^ 2) *
            (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
          6 * √(π / a) / R := by
        have hFub : ∫ θ in Ioc (0 : ℝ) (2 * π),
            ∫ c in S₁, rexp (-a * c ^ 2) *
              (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ =
            ∫ c in S₁, rexp (-a * c ^ 2) *
              ∫ θ in Ioc (0 : ℝ) (2 * π),
                (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ := by
          rw [MeasureTheory.integral_integral_swap]
          · refine setIntegral_congr_fun hS₁m fun c _ => ?_
            rw [MeasureTheory.integral_const_mul]
          · have hprod : Integrable (fun p : ℝ × ℝ => rexp (-a * p.2 ^ 2))
                ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict S₁)) :=
              (integrable_const (1 : ℝ)).mul_prod (hGint.integrableOn) |> fun h => by
                simpa using h
            refine hprod.mono' (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_of_le_one_right (Real.exp_pos _).le (inv_le_one_of_one_le₀ (by positivity))
        rw [hFub]
        have hθ_le : ∀ c ∈ S₁, ∫ θ in Ioc (0 : ℝ) (2 * π),
            (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤ 6 / R := by
          intro c hc
          have hper : ∀ θ, (1 + (2 * π * (c * ν 0 + R * Real.cos (θ - θ₀))) ^ 2)⁻¹ =
              (1 + (2 * π * (c * ν 0 + R * Real.cos ((θ + 2 * π) - θ₀))) ^ 2)⁻¹ := fun θ => by
            rw [show θ + 2 * π - θ₀ = (θ - θ₀) + 2 * π by ring, Real.cos_add_two_pi]
          have hcongr : ∫ θ in Ioc (0 : ℝ) (2 * π),
              (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ =
              ∫ θ in Ioc (-π) π, (1 + (2 * π * (c * ν 0 + R * Real.cos θ)) ^ 2)⁻¹ := by
            have h1 : ∀ θ, (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ =
                (1 + (2 * π * (c * ν 0 + R * Real.cos (θ - θ₀))) ^ 2)⁻¹ := fun θ => by
              rw [add_assoc, htrig θ]
            simp_rw [h1]
            have hshift := Real.integral_comp_sub_right_Ioc_two_pi
              (f := fun u : ℝ => (1 + (2 * π * (c * ν 0 + R * Real.cos u)) ^ 2)⁻¹)
              (fun u => by simp [Real.cos_add_two_pi]) θ₀
            -- Use periodicity on `[0, 2π]` -> `[-π, π]`!
            have hper2 : Function.Periodic (fun u : ℝ =>
                (1 + (2 * π * (c * ν 0 + R * Real.cos u)) ^ 2)⁻¹) (2 * π) := fun u => by
              simp [Real.cos_add_two_pi]
            have h2 := hper2.intervalIntegral_add_eq (-π) (-θ₀)
            rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * π),
              ← intervalIntegral.integral_of_le (by linarith : -π ≤ π)]
            rw [intervalIntegral.integral_comp_sub_right]
            simpa [show (0 : ℝ) - θ₀ = -θ₀ by ring, show 2 * π - θ₀ = -θ₀ + 2 * π by ring,
              show -π + 2 * π = π by ring] using h2.symm
          rw [hcongr]
          exact integral_cos_lorentzian_le hR_half hc
        have h2 : ∫ c in S₁, rexp (-a * c ^ 2) *
            ∫ θ in Ioc (0 : ℝ) (2 * π),
              (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
            ∫ c : ℝ, rexp (-a * c ^ 2) * (6 / R) := by
          have hsub : ∫ c in S₁, rexp (-a * c ^ 2) *
              ∫ θ in Ioc (0 : ℝ) (2 * π),
                (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
              ∫ c in S₁, rexp (-a * c ^ 2) * (6 / R) :=
            setIntegral_mono_on
              (by
                refine (hGint.const_mul (6 / R)).integrableOn.mono' ?_ ?_
                · exact ((hGint.aestronglyMeasurable).mul
                    (Continuous.aestronglyMeasurable (by
                      refine continuous_of_dominated (by fun_prop)
                        (fun c' => Filter.Eventually.of_forall fun θ => by
                          rw [Real.norm_of_nonneg (by positivity)]
                          exact inv_le_one_of_one_le₀ (by positivity))
                        (integrableOn_const (by simp)) (Filter.Eventually.of_forall fun θ => by fun_prop))))
                · refine (ae_restrict_iff' hS₁m).2 (Filter.Eventually.of_forall fun c hc => ?_)
                  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
                    (setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity))]
                  rw [mul_comm (6 / R)]
                  exact mul_le_mul_of_nonneg_left (hθ_le c hc) (Real.exp_pos _).le)
              (hGint.mul_const (6 / R)).integrableOn hS₁m fun c hc =>
                mul_le_mul_of_nonneg_left (hθ_le c hc) (Real.exp_pos _).le
          exact hsub.trans (MeasureTheory.setIntegral_le_integral (hGint.mul_const (6 / R))
            (Filter.Eventually.of_forall fun c => by positivity))
        rw [integral_mul_const, hG] at h2
        linarith [show √(π / a) * (6 / R) = 6 * √(π / a) / R by ring]
      have hS₂_bound : ∫ θ in Ioc (0 : ℝ) (2 * π),
          ∫ c in S₂, rexp (-a * c ^ 2) *
            (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
          π / (√a * R) := by
        by_cases h0 : ν 0 = 0
        · have hempty : S₂ = ∅ := by
            ext c; simp [S₂, S₁, h0, hR0.le]
          simp [hempty]; positivity
        · have hν0_pos : 0 < |ν 0| := abs_pos.2 h0
          have hinner₂ : ∀ θ, ∫ c in S₂, rexp (-a * c ^ 2) *
              (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
              1 / (2 * √a * R) := by
            intro θ
            have hlor : Integrable (fun c : ℝ =>
                (1 + (2 * π * ν 0 * c + 2 * π * (ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹) :=
              (integrable_inv_one_add_sq.comp_add_right _).comp_mul_left' (mul_ne_zero (by positivity) h0)
            have h1 : ∫ c in S₂, rexp (-a * c ^ 2) *
                (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
                rexp (-a * (R / |ν 0|) ^ 2 / 4) *
                  ∫ c : ℝ, (1 + (2 * π * ν 0 * c + 2 * π * (ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ := by
              rw [← integral_const_mul]
              have hsub : ∫ c in S₂, rexp (-a * c ^ 2) *
                  (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
                  ∫ c in S₂, rexp (-a * (R / |ν 0|) ^ 2 / 4) *
                    (1 + (2 * π * ν 0 * c + 2 * π * (ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ := by
                refine setIntegral_mono_on ?_ (hlor.const_mul _).integrableOn hS₁m.compl fun c hc => ?_
                · refine hGint.integrableOn.mono' (by fun_prop) (Filter.Eventually.of_forall fun c => ?_)
                  rw [Real.norm_of_nonneg (by positivity)]
                  exact mul_le_of_le_one_right (Real.exp_pos _).le (inv_le_one_of_one_le₀ (by positivity))
                · have hgt : R / 2 < |c * ν 0| := not_le.1 hc
                  have hc_ge : R / (2 * |ν 0|) < |c| := by
                    rw [abs_mul] at hgt; rw [div_lt_iff₀ (by positivity)]; linarith
                  have hcsq : (R / |ν 0|) ^ 2 / 4 ≤ c ^ 2 := by
                    rw [← sq_abs c]
                    have : (R / (2 * |ν 0|)) ^ 2 ≤ |c| ^ 2 := by nlinarith [abs_nonneg c]
                    linarith [show (R / (2 * |ν 0|)) ^ 2 = (R / |ν 0|) ^ 2 / 4 by ring]
                  have hexp : rexp (-a * c ^ 2) ≤ rexp (-a * (R / |ν 0|) ^ 2 / 4) :=
                    Real.exp_le_exp.2 (by nlinarith)
                  have heq : (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2 =
                      (2 * π * ν 0 * c + 2 * π * (ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2 := by ring
                  rw [heq]; exact mul_le_mul_of_nonneg_right hexp (by positivity)
              exact hsub.trans (MeasureTheory.setIntegral_le_integral (hlor.const_mul _)
                (Filter.Eventually.of_forall fun c => by positivity))
            refine h1.trans ?_
            rw [integral_inv_one_add_sq_affine (mul_ne_zero (by positivity) h0), abs_mul,
              abs_of_pos (by positivity)]
            have hcancel : rexp (-a * (R / |ν 0|) ^ 2 / 4) * (π / (2 * π * |ν 0|)) =
                (1 / (2 * R)) * ((R / |ν 0|) * rexp (-a * (R / |ν 0|) ^ 2 / 4)) := by
              field_simp [hpi.ne', hR0.ne', hν0_pos.ne']; ring
            rw [hcancel]
            have hbound := mul_exp_neg_sq_le ha (show (0 : ℝ) ≤ R / |ν 0| by positivity)
            calc (1 / (2 * R)) * ((R / |ν 0|) * rexp (-a * (R / |ν 0|) ^ 2 / 4))
                ≤ (1 / (2 * R)) * (1 / √a) := by gcongr
              _ = 1 / (2 * √a * R) := by field_simp [hR0.ne', (Real.sqrt_pos.2 ha).ne']; ring
          have h2 := setIntegral_mono_on
            (ContinuousOn.integrableOn_Icc (continuousOn_of_forall_continuousAt fun θ _ =>
              continuousAt_of_dominated (by fun_prop)
                (Filter.Eventually.of_forall fun θ' => Filter.Eventually.of_forall fun c => by
                  rw [Real.norm_of_nonneg (by positivity)]
                  exact mul_le_of_le_one_right (Real.exp_pos _).le (inv_le_one_of_one_le₀ (by positivity)))
                hGint.integrableOn (Filter.Eventually.of_forall fun c => by fun_prop)) |>.mono_set Ioc_subset_Icc_self)
            (integrableOn_const (by simp)) measurableSet_Ioc fun θ _ => hinner₂ θ
          simpa [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * π),
            show 2 * π * (1 / (2 * √a * R)) = π / (√a * R) by field_simp [hR0.ne', (Real.sqrt_pos.2 ha).ne']; ring]
            using h2
      -- Sum `S₁` and `S₂`, using `√(1 + ‖ν‖²) ≤ 2 ‖ν‖ ≤ 4 R`
      have htot_eq : ∫ θ in Ioc (0 : ℝ) (2 * π),
          ∫ c : ℝ, rexp (-a * c ^ 2) *
            (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ =
          (∫ θ in Ioc (0 : ℝ) (2 * π),
            ∫ c in S₁, rexp (-a * c ^ 2) *
              (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹) +
          (∫ θ in Ioc (0 : ℝ) (2 * π),
            ∫ c in S₂, rexp (-a * c ^ 2) *
              (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹) := by
        rw [← integral_add]
        · refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
          have hintc : Integrable (fun c : ℝ => rexp (-a * c ^ 2) *
              (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹) :=
            hGint.mono' (by fun_prop) (Filter.Eventually.of_forall fun c => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact mul_le_of_le_one_right (Real.exp_pos _).le (inv_le_one_of_one_le₀ (by positivity)))
          rw [← integral_add_compl hS₁m hintc]
        · exact (ContinuousOn.integrableOn_Icc (continuousOn_of_forall_continuousAt fun θ _ =>
            continuousAt_of_dominated (by fun_prop)
              (Filter.Eventually.of_forall fun θ' => Filter.Eventually.of_forall fun c => by
                rw [Real.norm_of_nonneg (by positivity)]
                exact mul_le_of_le_one_right (Real.exp_pos _).le (inv_le_one_of_one_le₀ (by positivity)))
              hGint.integrableOn (Filter.Eventually.of_forall fun c => by fun_prop))).mono_set Ioc_subset_Icc_self
        · exact (ContinuousOn.integrableOn_Icc (continuousOn_of_forall_continuousAt fun θ _ =>
            continuousAt_of_dominated (by fun_prop)
              (Filter.Eventually.of_forall fun θ' => Filter.Eventually.of_forall fun c => by
                rw [Real.norm_of_nonneg (by positivity)]
                exact mul_le_of_le_one_right (Real.exp_pos _).le (inv_le_one_of_one_le₀ (by positivity)))
              hGint.integrableOn (Filter.Eventually.of_forall fun c => by fun_prop))).mono_set Ioc_subset_Icc_self
      rw [htot_eq]
      have hsum : 6 * √(π / a) / R + π / (√a * R) ≤ C / √(1 + ‖ν‖ ^ 2) := by
        have hsq4 : √(1 + ‖ν‖ ^ 2) ≤ 4 * R := by linarith
        rw [le_div_iff₀ hsq_pos]
        have h1 : (6 * √(π / a) / R + π / (√a * R)) * (4 * R) =
            24 * √(π / a) + 4 * π / √a := by field_simp [hR0.ne', (Real.sqrt_pos.2 ha).ne']; ring
        have h2 : (6 * √(π / a) / R + π / (√a * R)) * √(1 + ‖ν‖ ^ 2) ≤
            24 * √(π / a) + 4 * π / √a := by
          calc _ ≤ (6 * √(π / a) / R + π / (√a * R)) * (4 * R) := by
                gcongr; positivity
            _ = 24 * √(π / a) + 4 * π / √a := h1
        have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
        have hC_ge : 24 * √(π / a) + 4 * π / √a ≤ C := by
          simp only [C]
          -- Note `4 * π * √(π/a) + 12 * √(π/a) ≥ 24 * √(π/a)` since `4 π ≥ 12`!
          -- And wait: `2 π / √a` vs `4 π / √a` — bump `2 * π / √a` to `4 * π / √a` in RHS if needed,
          -- OR observe `4 * R` came from `√(1+‖ν‖²) ≤ 2 ‖ν‖ ≤ 4 R`, actually `R ≥ √3/2 ‖ν‖` so
          -- `√(1+‖ν‖²) ≤ √2 ‖ν‖ ≤ (2 √2 / √3) R < 2 R`!!
          -- Indeed `1 + ‖ν‖² ≤ 2 ‖ν‖² ≤ (8/3) (ν₁² + ν₂²) ≤ 4 R²`, so **`√(1 + ‖ν‖²) ≤ 2 * R`**!
          have hsq2 : √(1 + ‖ν‖ ^ 2) ≤ 2 * R := by
            have hnsq : ‖ν‖ ^ 2 = ν 0 ^ 2 + (ν 1 ^ 2 + ν 2 ^ 2) := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
              simp only [Real.norm_eq_abs, sq_abs]; ring
            have h0sq : ν 0 ^ 2 < ‖ν‖ ^ 2 / 4 := by
              rw [← sq_abs (ν 0)]; nlinarith [abs_nonneg (ν 0)]
            have hR2 : 1 + ‖ν‖ ^ 2 ≤ (2 * R) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
            calc √(1 + ‖ν‖ ^ 2) ≤ √((2 * R) ^ 2) := Real.sqrt_le_sqrt hR2
              _ = 2 * R := Real.sqrt_sq (by positivity)
          have h1' : (6 * √(π / a) / R + π / (√a * R)) * (2 * R) =
              12 * √(π / a) + 2 * π / √a := by field_simp [hR0.ne', (Real.sqrt_pos.2 ha).ne']; ring
          have h2' : (6 * √(π / a) / R + π / (√a * R)) * √(1 + ‖ν‖ ^ 2) ≤
              12 * √(π / a) + 2 * π / √a := by
            calc _ ≤ (6 * √(π / a) / R + π / (√a * R)) * (2 * R) := by gcongr; positivity
              _ = 12 * √(π / a) + 2 * π / √a := h1'
          linarith [show (0 : ℝ) ≤ 4 * π * √(π / a) + 4 * π by positivity]
        -- Direct chain via `hsq2`
        have hsq2 : √(1 + ‖ν‖ ^ 2) ≤ 2 * R := by
          have hnsq : ‖ν‖ ^ 2 = ν 0 ^ 2 + (ν 1 ^ 2 + ν 2 ^ 2) := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
            simp only [Real.norm_eq_abs, sq_abs]; ring
          have h0sq : ν 0 ^ 2 < ‖ν‖ ^ 2 / 4 := by
            rw [← sq_abs (ν 0)]; nlinarith [abs_nonneg (ν 0)]
          have hR2 : 1 + ‖ν‖ ^ 2 ≤ (2 * R) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
          calc √(1 + ‖ν‖ ^ 2) ≤ √((2 * R) ^ 2) := Real.sqrt_le_sqrt hR2
            _ = 2 * R := Real.sqrt_sq (by positivity)
        have h1' : (6 * √(π / a) / R + π / (√a * R)) * (2 * R) =
            12 * √(π / a) + 2 * π / √a := by field_simp [hR0.ne', (Real.sqrt_pos.2 ha).ne']; ring
        have h2' : (6 * √(π / a) / R + π / (√a * R)) * √(1 + ‖ν‖ ^ 2) ≤
            12 * √(π / a) + 2 * π / √a := by
          calc _ ≤ (6 * √(π / a) / R + π / (√a * R)) * (2 * R) := by gcongr; positivity
            _ = 12 * √(π / a) + 2 * π / √a := h1'
        simp only [C]
        linarith [show (0 : ℝ) ≤ 4 * π * √(π / a) + 4 * π by positivity]
      linarith [hS₁_bound, hS₂_bound, hsum]

end CylRadon


/-! ## Section 2: Cylindrical Representation & `O(1 / √(1 + ‖ν‖²))` Bend-Derivative Bounds -/

section BendSymbolDerivs

/-- Cylindrical kernel density `H(F, ε, i, j, κ, c, θ, r)`: smooth on `(0, ∞) × ℝ × ℝ × ℝ`,
representing `r² · cutNormalKernel` at `Δ = (r c, r cos θ, r sin θ)` for BOTH `r > 0` and `r < 0`. -/
def cylKernelH (F ε : ℝ) (i j : Fin 6) (κ c θ r : ℝ) : ℝ :=
  (chiMoment F (chiScaleRadius F) (chiScale F) κ / κ) *
    rexp (-F * (c ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
    kernelTensorVec (c - κ * r) (Real.cos θ) (Real.sin θ) i *
    kernelTensorVec (c + κ * r) (Real.cos θ) (Real.sin θ) j *
    psiCut ε (c - κ * r) ^ 2

/-- Evenness of `cylKernelH` under `(c, θ, r) ↦ (-c, θ + π, -r)`. -/
lemma cylKernelH_flip (F ε : ℝ) (i j : Fin 6) (κ c θ r : ℝ) :
    cylKernelH F ε i j κ (-c) (θ + π) (-r) = cylKernelH F ε i j κ c θ r := by
  unfold cylKernelH
  rw [Real.cos_add_pi, Real.sin_add_pi, neg_sq, neg_sq]
  have h1 : -c - κ * (-r) = -(c - κ * r) := by ring
  have h2 : -c + κ * (-r) = -(c + κ * r) := by ring
  rw [h1, h2, kernelTensorVec_neg, kernelTensorVec_neg, psiCut_even]

/-- 1D Fourier decay via two integrations by parts with `+2π i r σ` phase (matching
`Real.fourierChar`): `‖∫ r : ℝ, (f r : ℂ) * e^{2π i r σ}‖ ≤ (∫ |f| + ∫ |f''|) / (1 + (2π σ)²)`. -/
lemma fourier_1d_ibp2_pos {f f' f'' : ℝ → ℝ} (hf : ∀ r, HasDerivAt f (f' r) r)
    (hf' : ∀ r, HasDerivAt f' (f'' r) r)
    (h0 : Integrable f) (h1 : Integrable f') (h2 : Integrable f'') (σ : ℝ) :
    ‖∫ r : ℝ, (f r : ℂ) * Complex.exp ((2 * π * r * σ : ℝ) * Complex.I)‖ ≤
      ((∫ r : ℝ, |f r|) + ∫ r : ℝ, |f'' r|) / (1 + (2 * π * σ) ^ 2) := by
  set I := ∫ r : ℝ, (f r : ℂ) * Complex.exp ((2 * π * r * σ : ℝ) * Complex.I)
  have hnorm0 : ‖I‖ ≤ ∫ r : ℝ, |f r| := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hibp : ∀ (g g' : ℝ → ℝ), (∀ r, HasDerivAt g (g' r) r) → Integrable g → Integrable g' →
      -(((2 * π * σ : ℝ) : ℂ) * Complex.I) *
        (∫ r : ℝ, (g r : ℂ) * Complex.exp ((2 * π * r * σ : ℝ) * Complex.I)) =
      ∫ r : ℝ, (g' r : ℂ) * Complex.exp ((2 * π * r * σ : ℝ) * Complex.I) := by
    intro g g' hg hgi hg'i
    have hderiv : ∀ r, HasDerivAt
        (fun t => (g t : ℂ) * Complex.exp ((2 * π * t * σ : ℝ) * Complex.I))
        ((g' r : ℂ) * Complex.exp ((2 * π * r * σ : ℝ) * Complex.I) +
          ((2 * π * σ : ℝ) : ℂ) * Complex.I *
            ((g r : ℂ) * Complex.exp ((2 * π * r * σ : ℝ) * Complex.I))) r := by
      intro r
      have he : HasDerivAt (fun t : ℝ => Complex.exp ((2 * π * t * σ : ℝ) * Complex.I))
          ((((2 * π * σ : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((2 * π * r * σ : ℝ) * Complex.I)) r := by
        have hl : HasDerivAt (fun t : ℝ => 2 * π * t * σ) (2 * π * σ) r :=
          (((hasDerivAt_id r).const_mul (2 * π)).mul_const σ).congr_deriv (by ring)
        simpa [mul_comm] using (hl.ofReal_comp.mul_const Complex.I).cexp
      exact ((hg r).ofReal_comp.mul he).congr_deriv (by ring)
    have hint1 : Integrable (fun r => (g r : ℂ) * Complex.exp ((2 * π * r * σ : ℝ) * Complex.I)) :=
      hgi.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun r => by
        rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one])
    have hint2 : Integrable (fun r => (g' r : ℂ) * Complex.exp ((2 * π * r * σ : ℝ) * Complex.I)) :=
      hg'i.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun r => by
        rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one])
    have hzero := MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv
      (hint2.add (hint1.const_mul _)) hint1
    rw [integral_add hint2 (hint1.const_mul _), integral_const_mul] at hzero
    calc -(((2 * π * σ : ℝ) : ℂ) * Complex.I) *
          (∫ r : ℝ, (g r : ℂ) * Complex.exp ((2 * π * r * σ : ℝ) * Complex.I))
        = -((((2 * π * σ : ℝ) : ℂ) * Complex.I) *
            (∫ r : ℝ, (g r : ℂ) * Complex.exp ((2 * π * r * σ : ℝ) * Complex.I))) := by ring
      _ = ∫ r : ℝ, (g' r : ℂ) * Complex.exp ((2 * π * r * σ : ℝ) * Complex.I) :=
          (eq_neg_of_add_eq_zero_left hzero).symm
  have hibp2 : -((2 * π * σ) ^ 2 : ℝ) • I =
      ∫ r : ℝ, (f'' r : ℂ) * Complex.exp ((2 * π * r * σ : ℝ) * Complex.I) := by
    have hA := hibp f f' hf h0 h1
    have hB := hibp f' f'' hf' h1 h2
    rw [← hA] at hB
    have hsq : (-(((2 * π * σ : ℝ) : ℂ) * Complex.I)) *
        (-(((2 * π * σ : ℝ) : ℂ) * Complex.I)) = (-((2 * π * σ) ^ 2 : ℝ) : ℂ) := by
      have : (-(((2 * π * σ : ℝ) : ℂ) * Complex.I)) * (-(((2 * π * σ : ℝ) : ℂ) * Complex.I)) =
          ((2 * π * σ : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      rw [this, Complex.I_sq]; push_cast; ring
    rw [← mul_assoc, hsq] at hB
    simpa [Complex.real_smul] using hB
  have hnorm2 : (2 * π * σ) ^ 2 * ‖I‖ ≤ ∫ r : ℝ, |f'' r| := by
    have h1 := congrArg (‖·‖) hibp2
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)] at h1
    rw [h1]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Continuity of `ν ↦ cutSymCLM F (α 0) (α 1) (α 2) ε ν` for any `α` in the open tube. -/
theorem continuous_cutSymCLM_nu {F κ_min κ_max ε : ℝ} (hF : 1 ≤ F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hε : 0 < ε) {α : E3}
    (hα : ∀ θ, κ_min / 2 ≤ bendForm (α 0) (α 1) (α 2) (Real.cos θ) (Real.sin θ) ∧
      bendForm (α 0) (α 1) (α 2) (Real.cos θ) (Real.sin θ) ≤ 2 * κ_max) :
    Continuous (fun ν : E3 => cutSymCLM F (α 0) (α 1) (α 2) ε ν) :=
  continuous_cutSymCLM hF (half_pos hκmin) (by linarith) hε hα

/-- Elementary polynomial-times-Gaussian bound via `Real.pow_div_factorial_le_exp`. -/
lemma one_add_abs_pow_mul_exp_neg_sq_le (n : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (1 + |x|) ^ n * rexp (-a * x ^ 2) ≤ (2 + a⁻¹) ^ n * (n.factorial : ℝ) * rexp 1 := by
  have h1 : 1 + |x| ≤ (2 + a⁻¹) * (1 + a * x ^ 2) := by
    have hax : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
    have h2 : 1 + |x| ≤ 2 + x ^ 2 := by linarith
    have h3 : (2 + a⁻¹) * (1 + a * x ^ 2) = 2 + a⁻¹ + (2 * a + 1) * x ^ 2 := by
      field_simp [ha.ne']; ring
    rw [h3]
    nlinarith [inv_pos.2 ha, sq_nonneg x]
  have hpow : (1 + |x|) ^ n ≤ (2 + a⁻¹) ^ n * (1 + a * x ^ 2) ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 n
  have hexp : (1 + a * x ^ 2) ^ n * rexp (-a * x ^ 2) ≤ (n.factorial : ℝ) * rexp 1 := by
    have hle := Real.pow_div_factorial_le_exp (1 + a * x ^ 2) (by positivity) n
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hmul : (1 + a * x ^ 2) ^ n ≤ (n.factorial : ℝ) * rexp (1 + a * x ^ 2) :=
      (div_le_iff₀ hfac).1 hle
    calc (1 + a * x ^ 2) ^ n * rexp (-a * x ^ 2)
        ≤ ((n.factorial : ℝ) * rexp (1 + a * x ^ 2)) * rexp (-a * x ^ 2) := by gcongr
      _ = (n.factorial : ℝ) * (rexp (1 + a * x ^ 2) * rexp (-a * x ^ 2)) := by ring
      _ = (n.factorial : ℝ) * rexp 1 := by rw [← Real.exp_add]; ring_nf
  calc (1 + |x|) ^ n * rexp (-a * x ^ 2)
      ≤ ((2 + a⁻¹) ^ n * (1 + a * x ^ 2) ^ n) * rexp (-a * x ^ 2) := by gcongr
    _ = (2 + a⁻¹) ^ n * ((1 + a * x ^ 2) ^ n * rexp (-a * x ^ 2)) := by ring
    _ ≤ (2 + a⁻¹) ^ n * ((n.factorial : ℝ) * rexp 1) := by gcongr
    _ = (2 + a⁻¹) ^ n * (n.factorial : ℝ) * rexp 1 := by ring

/-- Uniform bound on `kernelTensorVec v (cos θ) (sin θ) i`. -/
lemma abs_kernelTensorVec_le (v θ : ℝ) (i : Fin 6) :
    |kernelTensorVec v (Real.cos θ) (Real.sin θ) i| ≤ 2 * (1 + |v|) ^ 2 := by
  have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hs : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  fin_cases i <;> unfold kernelTensorVec <;> dsimp only
  · rw [abs_pow]; nlinarith [abs_nonneg v]
  · rw [abs_pow]; nlinarith [abs_nonneg v, pow_le_one₀ (abs_nonneg _) hc (n := 2)]
  · rw [abs_pow]; nlinarith [abs_nonneg v, pow_le_one₀ (abs_nonneg _) hs (n := 2)]
  · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have h1 : |v| * |Real.cos θ| ≤ |v| := mul_le_of_le_one_right (abs_nonneg v) hc
    nlinarith [abs_nonneg v, Real.sqrt_nonneg 2]
  · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have h1 : |v| * |Real.sin θ| ≤ |v| := mul_le_of_le_one_right (abs_nonneg v) hs
    nlinarith [abs_nonneg v, Real.sqrt_nonneg 2]
  · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have h1 : |Real.cos θ| * |Real.sin θ| ≤ 1 := by
      calc |Real.cos θ| * |Real.sin θ| ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    nlinarith [abs_nonneg v, Real.sqrt_nonneg 2]

/-- Uniform separable Gaussian bound on `cylKernelH` over `κ ∈ [κ_min / 4, 4 κ_max]`. -/
lemma abs_cylKernelH_le {F κ_min κ_max ε : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) :
    ∃ M > 0, ∀ (i j : Fin 6) {κ : ℝ}, κ_min / 4 ≤ κ → κ ≤ 4 * κ_max →
      ∀ (c θ r : ℝ),
        |cylKernelH F ε i j κ c θ r| ≤
          M * rexp (-(F / (16 * κ_max)) * c ^ 2) * rexp (-(F * κ_min / 16) * r ^ 2) := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  have hS0 : 0 < chiScaleRadius F := ScatCutKernelFourier3D.chiScaleRadius_pos hF
  set a := F / (16 * κ_max)
  set b := F * κ_min / 16
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  set Cχ : ℝ := (4 / κ_min) * (rexp (F * chiScaleRadius F ^ 2 / (2 * (κ_min / 4))) *
    (∫ lam in (-chiScaleRadius F)..(chiScaleRadius F), chiScale F lam ^ 2) + 1)
  have hCχ : 0 < Cχ := by
    have hint : 0 ≤ ∫ lam in (-chiScaleRadius F)..(chiScaleRadius F), chiScale F lam ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    positivity
  set Pc := (2 + a⁻¹) ^ 4 * ((Nat.factorial 4 : ℕ) : ℝ) * rexp 1
  set Pr := (2 + b⁻¹) ^ 4 * ((Nat.factorial 4 : ℕ) : ℝ) * rexp 1
  set M := Cχ * 4 * (1 + 4 * κ_max) ^ 4 * Pc * Pr
  refine ⟨M, by positivity, fun i j {κ} hκlo hκhi c θ r => ?_⟩
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκlo
  unfold cylKernelH
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (sq_nonneg _)]
  have hcm := ScatteringTensorFrozenKernel3D.chiMoment_bounds hF (by positivity : 0 < κ_min / 4)
    hS0 hκlo hκhi (ScatCutKernelFourier3D.continuous_chiScale F)
  have h1 : |chiMoment F (chiScaleRadius F) (chiScale F) κ / κ| ≤ Cχ := by
    rw [abs_of_nonneg (div_nonneg hcm.1 hκ0.le)]
    calc chiMoment F (chiScaleRadius F) (chiScale F) κ / κ
        ≤ chiMoment F (chiScaleRadius F) (chiScale F) κ / (κ_min / 4) :=
          div_le_div_of_nonneg_left hcm.1 (by positivity) hκlo
      _ = (4 / κ_min) * chiMoment F (chiScaleRadius F) (chiScale F) κ := by
          field_simp [hκmin.ne']
      _ ≤ Cχ := by
          dsimp only [Cχ]
          have : chiMoment F (chiScaleRadius F) (chiScale F) κ ≤
              rexp (F * chiScaleRadius F ^ 2 / (2 * (κ_min / 4))) *
                (∫ lam in (-chiScaleRadius F)..(chiScaleRadius F), chiScale F lam ^ 2) + 1 := by
            linarith [hcm.2]
          gcongr
  have h2 : rexp (-F * (c ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) ≤
      rexp (-2 * a * c ^ 2) * rexp (-2 * b * r ^ 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hc_le : 2 * a * c ^ 2 ≤ F * (c ^ 2 / (2 * κ)) := by
      dsimp only [a]
      have hdiv : 1 / (8 * κ_max) ≤ 1 / (2 * κ) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ F * c ^ 2)
      calc 2 * (F / (16 * κ_max)) * c ^ 2 = F * c ^ 2 * (1 / (8 * κ_max)) := by ring
        _ ≤ F * c ^ 2 * (1 / (2 * κ)) := hmul
        _ = F * (c ^ 2 / (2 * κ)) := by ring
    have hr_le : 2 * b * r ^ 2 ≤ F * (κ * r ^ 2 / 2) := by
      dsimp only [b]; nlinarith [sq_nonneg r]
    linarith
  have h3 := abs_kernelTensorVec_le (c - κ * r) θ i
  have h4 := abs_kernelTensorVec_le (c + κ * r) θ j
  have h5 : psiCut ε (c - κ * r) ^ 2 ≤ 1 := ScatCutKernelFourier3D.psiCut_sq_le_one ε _
  have hcr : ∀ s : ℝ, |s| = 1 → 1 + |c + s * (κ * r)| ≤ (1 + 4 * κ_max) * (1 + |c|) * (1 + |r|) := by
    intro s hs
    have hab : |c + s * (κ * r)| ≤ |c| + 4 * κ_max * |r| := by
      calc |c + s * (κ * r)| ≤ |c| + |s * (κ * r)| := abs_add_le _ _
        _ = |c| + |s| * (|κ| * |r|) := by rw [abs_mul, abs_mul]
        _ = |c| + κ * |r| := by rw [hs, one_mul, abs_of_pos hκ0]
        _ ≤ |c| + 4 * κ_max * |r| := by gcongr
    nlinarith [abs_nonneg c, abs_nonneg r, hκmax]
  have hcr_minus : 1 + |c - κ * r| ≤ (1 + 4 * κ_max) * (1 + |c|) * (1 + |r|) := by
    have := hcr (-1) (by norm_num)
    simpa [sub_eq_add_neg] using this
  have hcr_plus : 1 + |c + κ * r| ≤ (1 + 4 * κ_max) * (1 + |c|) * (1 + |r|) := by
    have := hcr 1 (by norm_num)
    simpa using this
  have hprod_k : |kernelTensorVec (c - κ * r) (Real.cos θ) (Real.sin θ) i| *
      |kernelTensorVec (c + κ * r) (Real.cos θ) (Real.sin θ) j| ≤
      4 * (1 + 4 * κ_max) ^ 4 * ((1 + |c|) ^ 4 * (1 + |r|) ^ 4) := by
    calc _ ≤ (2 * (1 + |c - κ * r|) ^ 2) * (2 * (1 + |c + κ * r|) ^ 2) := by gcongr
      _ ≤ (2 * ((1 + 4 * κ_max) * (1 + |c|) * (1 + |r|)) ^ 2) *
            (2 * ((1 + 4 * κ_max) * (1 + |c|) * (1 + |r|)) ^ 2) := by gcongr
      _ = 4 * (1 + 4 * κ_max) ^ 4 * ((1 + |c|) ^ 4 * (1 + |r|) ^ 4) := by ring
  have hpc := one_add_abs_pow_mul_exp_neg_sq_le 4 ha c
  have hpr := one_add_abs_pow_mul_exp_neg_sq_le 4 hb r
  have hexp_split : rexp (-2 * a * c ^ 2) * rexp (-2 * b * r ^ 2) =
      (rexp (-a * c ^ 2) * rexp (-a * c ^ 2)) * (rexp (-b * r ^ 2) * rexp (-b * r ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1 <;> congr 1 <;> ring
  calc _ ≤ (Cχ * (rexp (-2 * a * c ^ 2) * rexp (-2 * b * r ^ 2))) *
            (4 * (1 + 4 * κ_max) ^ 4 * ((1 + |c|) ^ 4 * (1 + |r|) ^ 4)) * 1 := by
          have h34 := hprod_k
          have h12 : |chiMoment F (chiScaleRadius F) (chiScale F) κ / κ| *
              rexp (-F * (c ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) ≤
              Cχ * (rexp (-2 * a * c ^ 2) * rexp (-2 * b * r ^ 2)) := by gcongr
          calc |chiMoment F (chiScaleRadius F) (chiScale F) κ / κ| *
                rexp (-F * (c ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
                |kernelTensorVec (c - κ * r) (Real.cos θ) (Real.sin θ) i| *
                |kernelTensorVec (c + κ * r) (Real.cos θ) (Real.sin θ) j| *
                psiCut ε (c - κ * r) ^ 2
              = (|chiMoment F (chiScaleRadius F) (chiScale F) κ / κ| *
                  rexp (-F * (c ^ 2 / (2 * κ) + κ * r ^ 2 / 2))) *
                (|kernelTensorVec (c - κ * r) (Real.cos θ) (Real.sin θ) i| *
                  |kernelTensorVec (c + κ * r) (Real.cos θ) (Real.sin θ) j|) *
                psiCut ε (c - κ * r) ^ 2 := by ring
            _ ≤ _ := by gcongr
    _ = Cχ * 4 * (1 + 4 * κ_max) ^ 4 *
          (((1 + |c|) ^ 4 * rexp (-a * c ^ 2)) * ((1 + |r|) ^ 4 * rexp (-b * r ^ 2))) *
          rexp (-a * c ^ 2) * rexp (-b * r ^ 2) := by rw [hexp_split]; ring
    _ ≤ Cχ * 4 * (1 + 4 * κ_max) ^ 4 * (Pc * Pr) * rexp (-a * c ^ 2) * rexp (-b * r ^ 2) := by
          gcongr
    _ = M * rexp (-a * c ^ 2) * rexp (-b * r ^ 2) := by dsimp only [M]; ring

private lemma continuous_cylKernelH_all {F ε : ℝ} (hε : 0 < ε) (i j : Fin 6)
    {a₁ a₂ b : ℝ} {κ_min : ℝ} (hκmin : 0 < κ_min)
    (hbend : ∀ θ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) :
    Continuous (fun p : ℝ × ℝ × ℝ =>
      cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1)) p.2.1 p.1 p.2.2) := by
  have hκc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
    unfold bendForm; fun_prop
  have hκne : ∀ θ, bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≠ 0 :=
    fun θ => (lt_of_lt_of_le hκmin (hbend θ)).ne'
  have hcm_c : Continuous (fun θ : ℝ =>
      chiMoment F (chiScaleRadius F) (chiScale F) (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) := by
    unfold chiMoment
    have hS : -chiScaleRadius F ≤ chiScaleRadius F ∨ chiScaleRadius F ≤ -chiScaleRadius F :=
      le_total _ _
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ lam => chiScale F lam ^ 2 *
        rexp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)))) ?_ (-chiScaleRadius F)
        (chiScaleRadius F)
    refine ((ScatCutKernelFourier3D.continuous_chiScale F).comp continuous_snd |>.pow 2).mul ?_
    refine Real.continuous_exp.comp (Continuous.div (by fun_prop)
      (continuous_const.mul (hκc.comp continuous_fst)) fun p => by
        exact mul_ne_zero two_ne_zero (hκne p.1))
  have hkt : ∀ k : Fin 6, Continuous (fun p : ℝ × ℝ × ℝ => kernelTensorVec p.1 p.2.1 p.2.2 k) := by
    intro k; fin_cases k <;> (unfold kernelTensorVec; dsimp only; fun_prop)
  unfold cylKernelH
  refine ((((hcm_c.comp continuous_fst).div (hκc.comp continuous_fst) fun p => hκne p.1).mul
    (Real.continuous_exp.comp (continuous_const.mul
      (((continuous_fst.comp continuous_snd).pow 2).div
          (continuous_const.mul (hκc.comp continuous_fst)) (fun p => mul_ne_zero two_ne_zero (hκne p.1))
        |>.add (((hκc.comp continuous_fst).mul ((continuous_snd.comp continuous_snd).pow 2)).div_const 2))))).mul
    ((hkt i).comp ((((continuous_fst.comp continuous_snd).sub
      ((hκc.comp continuous_fst).mul (continuous_snd.comp continuous_snd))).prodMk
      ((Real.continuous_cos.comp continuous_fst).prodMk (Real.continuous_sin.comp continuous_fst)))))).mul
    ((hkt j).comp ((((continuous_fst.comp continuous_snd).add
      ((hκc.comp continuous_fst).mul (continuous_snd.comp continuous_snd))).prodMk
      ((Real.continuous_cos.comp continuous_fst).prodMk (Real.continuous_sin.comp continuous_fst)))))
    |>.mul (((contDiff_psiCut hε).continuous.comp ((continuous_fst.comp continuous_snd).sub
      ((hκc.comp continuous_fst).mul (continuous_snd.comp continuous_snd)))).pow 2)

private lemma integrable_cylKernelH_r {F κ_min κ_max a₁ a₂ b ε : ℝ} (hF : 0 < F)
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    {θ : ℝ} (hκ : κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (i j : Fin 6) (c : ℝ) (ν : E3) :
    Integrable (fun r : ℝ =>
      (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
        Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
          Complex.I)) := by
  obtain ⟨M, _, hM⟩ := abs_cylKernelH_le (ε := ε) hF hκmin hκle
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  have hb : 0 < F * κ_min / 16 := by positivity
  have hdom : Integrable (fun r : ℝ =>
      (M * rexp (-(F / (16 * κ_max)) * c ^ 2)) * rexp (-(F * κ_min / 16) * r ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  have hcont : Continuous (fun r : ℝ =>
      (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
        Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
          Complex.I)) := by
    have hkt : ∀ k : Fin 6, Continuous (fun v : ℝ => kernelTensorVec v (Real.cos θ) (Real.sin θ) k) := by
      intro k; fin_cases k <;> (unfold kernelTensorVec; dsimp only; fun_prop)
    have hH : Continuous (fun r : ℝ =>
        cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r) := by
      unfold cylKernelH
      have h1 : Continuous (fun r : ℝ => c - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r) := by
        fun_prop
      have h2 : Continuous (fun r : ℝ => c + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r) := by
        fun_prop
      exact ((((continuous_const.mul (by fun_prop)).mul ((hkt i).comp h1)).mul
        ((hkt j).comp h2)).mul (((contDiff_psiCut hε).continuous.comp h1).pow 2))
    exact (Complex.continuous_ofReal.comp hH).mul (by fun_prop)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun r => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hM i j (by linarith [hκ.1]) (by linarith [hκ.2]) c θ r

private lemma integrable_cylKernelH_prod {F κ_min κ_max a₁ a₂ b ε : ℝ} (hF : 0 < F)
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    {θ : ℝ} (hκ : κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (i j : Fin 6) (ν : E3) :
    Integrable (Function.uncurry fun r c : ℝ =>
      (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
        Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
          Complex.I)) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  obtain ⟨M, _, hM⟩ := abs_cylKernelH_le (ε := ε) hF hκmin hκle
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  have ha : 0 < F / (16 * κ_max) := by positivity
  have hb : 0 < F * κ_min / 16 := by positivity
  have hdom : Integrable (fun p : ℝ × ℝ =>
      (M * rexp (-(F * κ_min / 16) * p.1 ^ 2)) * rexp (-(F / (16 * κ_max)) * p.2 ^ 2))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    ((integrable_exp_neg_mul_sq hb).integrableOn.const_mul M).mul_prod
      (integrable_exp_neg_mul_sq ha)
  have hcont : Continuous (Function.uncurry fun r c : ℝ =>
      (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
        Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
          Complex.I)) := by
    have hkt : ∀ k : Fin 6, Continuous (fun v : ℝ => kernelTensorVec v (Real.cos θ) (Real.sin θ) k) := by
      intro k; fin_cases k <;> (unfold kernelTensorVec; dsimp only; fun_prop)
    have h1 : Continuous (fun p : ℝ × ℝ => p.2 - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * p.1) := by
      fun_prop
    have h2 : Continuous (fun p : ℝ × ℝ => p.2 + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * p.1) := by
      fun_prop
    have hH : Continuous (fun p : ℝ × ℝ =>
        cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) p.2 θ p.1) := by
      unfold cylKernelH
      exact ((((continuous_const.mul (by fun_prop)).mul ((hkt i).comp h1)).mul
        ((hkt j).comp h2)).mul (((contDiff_psiCut hε).continuous.comp h1).pow 2))
    exact (Complex.continuous_ofReal.comp hH).mul (by fun_prop)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  dsimp only [Function.uncurry]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    hM i j (by linarith [hκ.1]) (by linarith [hκ.2]) p.2 θ p.1

private lemma integrable_cylKernelH_Ioi_c {F κ_min κ_max a₁ a₂ b ε : ℝ} (hF : 0 < F)
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    {θ : ℝ} (hκ : κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (i j : Fin 6) (ν : E3) :
    Integrable (fun c : ℝ => ∫ r in Ioi (0 : ℝ),
      (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
        Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
          Complex.I)) :=
  (integrable_cylKernelH_prod hF hκmin hκle hε hκ i j ν).integral_prod_right

private lemma integrable_cylKernelH_Iio_c {F κ_min κ_max a₁ a₂ b ε : ℝ} (hF : 0 < F)
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    {θ : ℝ} (hκ : κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (i j : Fin 6) (ν : E3) :
    Integrable (fun c : ℝ => ∫ r in Iio (0 : ℝ),
      (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
        Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
          Complex.I)) := by
  obtain ⟨M, _, hM⟩ := abs_cylKernelH_le (ε := ε) hF hκmin hκle
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  have ha : 0 < F / (16 * κ_max) := by positivity
  have hb : 0 < F * κ_min / 16 := by positivity
  have hdom : Integrable (fun p : ℝ × ℝ =>
      (M * rexp (-(F * κ_min / 16) * p.1 ^ 2)) * rexp (-(F / (16 * κ_max)) * p.2 ^ 2))
      ((volume.restrict (Iio (0 : ℝ))).prod volume) :=
    ((integrable_exp_neg_mul_sq hb).integrableOn.const_mul M).mul_prod
      (integrable_exp_neg_mul_sq ha)
  have hcont : Continuous (Function.uncurry fun r c : ℝ =>
      (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
        Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
          Complex.I)) := by
    have hkt : ∀ k : Fin 6, Continuous (fun v : ℝ => kernelTensorVec v (Real.cos θ) (Real.sin θ) k) := by
      intro k; fin_cases k <;> (unfold kernelTensorVec; dsimp only; fun_prop)
    have h1 : Continuous (fun p : ℝ × ℝ => p.2 - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * p.1) := by
      fun_prop
    have h2 : Continuous (fun p : ℝ × ℝ => p.2 + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * p.1) := by
      fun_prop
    have hH : Continuous (fun p : ℝ × ℝ =>
        cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) p.2 θ p.1) := by
      unfold cylKernelH
      exact ((((continuous_const.mul (by fun_prop)).mul ((hkt i).comp h1)).mul
        ((hkt j).comp h2)).mul (((contDiff_psiCut hε).continuous.comp h1).pow 2))
    exact (Complex.continuous_ofReal.comp hH).mul (by fun_prop)
  exact (hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
    dsimp only [Function.uncurry]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      hM i j (by linarith [hκ.1]) (by linarith [hκ.2]) p.2 θ p.1)).integral_prod_right

private lemma integrable_cylKernelH_polar {F κ_min κ_max a₁ a₂ b ε : ℝ} (hF : 0 < F)
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    (hbend : ∀ θ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (i j : Fin 6) (ν : E3) :
    Integrable (fun p : ℝ × ℝ => ∫ c : ℝ,
      (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos p.2) (Real.sin p.2)) c p.2 p.1 : ℂ) *
        Complex.exp ((2 * π * p.1 * (c * ν 0 + ν 1 * Real.cos p.2 + ν 2 * Real.sin p.2) : ℝ) *
          Complex.I))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π))) := by
  obtain ⟨M, _, hM⟩ := abs_cylKernelH_le (ε := ε) hF hκmin hκle
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  have ha : 0 < F / (16 * κ_max) := by positivity
  have hb : 0 < F * κ_min / 16 := by positivity
  set μp := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π))
  have hdom3 : Integrable (fun q : (ℝ × ℝ) × ℝ =>
      (M * rexp (-(F * κ_min / 16) * q.1.1 ^ 2)) * rexp (-(F / (16 * κ_max)) * q.2 ^ 2))
      (μp.prod volume) := by
    have h1 : Integrable (fun p : ℝ × ℝ => (M * rexp (-(F * κ_min / 16) * p.1 ^ 2)) * (1 : ℝ)) μp :=
      ((integrable_exp_neg_mul_sq hb).integrableOn.const_mul M).mul_prod
        (integrableOn_const (by simp))
    simpa [mul_one] using h1.mul_prod (integrable_exp_neg_mul_sq ha)
  have hcont3 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos q.1.2) (Real.sin q.1.2)) q.2 q.1.2 q.1.1 : ℂ) *
        Complex.exp ((2 * π * q.1.1 *
          (q.2 * ν 0 + ν 1 * Real.cos q.1.2 + ν 2 * Real.sin q.1.2) : ℝ) * Complex.I)) :=
    (Complex.continuous_ofReal.comp
      ((continuous_cylKernelH_all hε i j hκmin (fun θ => (hbend θ).1)).comp
        ((continuous_snd.comp continuous_fst).prodMk
          (continuous_snd.prodMk (continuous_fst.comp continuous_fst))))).mul (by fun_prop)
  exact (hdom3.mono' hcont3.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      hM i j (by linarith [(hbend q.1.2).1]) (by linarith [(hbend q.1.2).2])
        q.2 q.1.2 q.1.1)).integral_prod_left

private lemma integrable_cylKernelH_outer_set {F κ_min κ_max a₁ a₂ b ε : ℝ} (hF : 0 < F)
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    (hbend : ∀ θ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (i j : Fin 6) (ν : E3) (S : Set ℝ) :
    IntegrableOn (fun θ : ℝ => ∫ c : ℝ, ∫ r in S,
      (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
        Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
          Complex.I)) (Ioc (0 : ℝ) (2 * π)) := by
  obtain ⟨M, _, hM⟩ := abs_cylKernelH_le (ε := ε) hF hκmin hκle
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  have ha : 0 < F / (16 * κ_max) := by positivity
  have hb : 0 < F * κ_min / 16 := by positivity
  have hdom3 : Integrable (fun q : (ℝ × ℝ) × ℝ =>
      ((1 : ℝ) * (M * rexp (-(F / (16 * κ_max)) * q.1.2 ^ 2))) *
        rexp (-(F * κ_min / 16) * q.2 ^ 2))
      (((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume).prod (volume.restrict S)) :=
    ((integrableOn_const (by simp)).mul_prod
      ((integrable_exp_neg_mul_sq ha).const_mul M)).mul_prod
      (integrable_exp_neg_mul_sq hb).integrableOn
  have hcont3 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos q.1.1) (Real.sin q.1.1)) q.1.2 q.1.1 q.2 : ℂ) *
        Complex.exp ((2 * π * q.2 *
          (q.1.2 * ν 0 + ν 1 * Real.cos q.1.1 + ν 2 * Real.sin q.1.1) : ℝ) * Complex.I)) :=
    (Complex.continuous_ofReal.comp
      ((continuous_cylKernelH_all hε i j hκmin (fun θ => (hbend θ).1)).comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))).mul (by fun_prop)
  have h3 : Integrable (fun q : (ℝ × ℝ) × ℝ =>
      (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos q.1.1) (Real.sin q.1.1)) q.1.2 q.1.1 q.2 : ℂ) *
        Complex.exp ((2 * π * q.2 *
          (q.1.2 * ν 0 + ν 1 * Real.cos q.1.1 + ν 2 * Real.sin q.1.1) : ℝ) * Complex.I))
      (((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume).prod (volume.restrict S)) :=
    hdom3.mono' hcont3.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one,
        one_mul]
      exact hM i j (by linarith [(hbend q.1.1).1]) (by linarith [(hbend q.1.1).2])
        q.1.2 q.1.1 q.2)
  exact h3.integral_prod_left.integral_prod_left

private lemma integrable_cylKernelH_Ioi_outer {F κ_min κ_max a₁ a₂ b ε : ℝ} (hF : 0 < F)
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    (hbend : ∀ θ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (i j : Fin 6) (ν : E3) :=
  integrable_cylKernelH_outer_set hF hκmin hκle hε hbend i j ν (Ioi 0)

private lemma integrable_cylKernelH_Iio_outer {F κ_min κ_max a₁ a₂ b ε : ℝ} (hF : 0 < F)
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    (hbend : ∀ θ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (i j : Fin 6) (ν : E3) :=
  integrable_cylKernelH_outer_set hF hκmin hκle hε hbend i j ν (Iio 0)

/-- Cylindrical-coordinate representation of `scatCutMatSym` with exact `+2πi` phase
matching `ScatCutKernelFourier3D.fourier_cutNormalKernel`. -/
theorem scatCutMatSym_eq_cyl_integral {F κ_min κ_max a₁ a₂ b ε : ℝ} (hF : 1 ≤ F)
    (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    (hbend : ∀ θ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (i j : Fin 6) (ν : E3) :
    scatCutMatSym F a₁ a₂ b (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
        (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) i j =
      (1 / 2 : ℂ) * ∫ θ in Ioc (0 : ℝ) (2 * π), ∫ c : ℝ, ∫ r : ℝ,
        (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
          Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
            Complex.I) := by
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF
  have hS0 : 0 < chiScaleRadius F := ScatCutKernelFourier3D.chiScaleRadius_pos hF0
  rw [← fourier_cutNormalKernel hF0 hκmin hS0 hbend
    (ScatCutKernelFourier3D.continuous_chiScale F)
    ((contDiff_psiCut hε).continuous.pow 2)
    (fun t => by rw [psiCut_even]) zero_le_one
    (fun t => by rw [abs_of_nonneg (sq_nonneg _)]; exact ScatCutKernelFourier3D.psiCut_sq_le_one ε t)
    i j ν]
  -- Pull back `∫ Δ, cutNormalKernel Δ * Real.fourierChar ⟨Δ, ν⟩` via `e3ToProd` + `polarCoord`
  -- (exact same 20-line calculation as `fourier_cutNormalKernel`, followed by `cylKernelH_flip`
  -- to extend `r ∈ Ioi 0` to `r ∈ ℝ` with factor `1 / 2`).
  have hK_int := integrable_cutNormalKernel hF0 hκmin hS0 hbend
    (ScatCutKernelFourier3D.continuous_chiScale F)
    ((contDiff_psiCut hε).continuous.pow 2) zero_le_one
    (fun t => by rw [abs_of_nonneg (sq_nonneg _)]; exact ScatCutKernelFourier3D.psiCut_sq_le_one ε t)
    i j
  have hchar_cont : Continuous (fun Δ : E3 => (Real.fourierChar (inner ℝ Δ ν) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_inner.comp (continuous_id.prodMk continuous_const)))
  have hfull_int : Integrable (fun Δ : E3 =>
      ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
        (fun μ => psiCut ε μ ^ 2) i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ)) :=
    hK_int.norm.mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hK_int.aestronglyMeasurable).mul
        hchar_cont.aestronglyMeasurable)
      (.of_forall fun Δ => by rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one])
  -- Pullback to `Ioi 0 × Ioo (-π) π × ℝ`, switch `Ioo (-π) π` to `Ioc 0 (2π)` by periodicity,
  -- swap `(r, c)` by Fubini, and double via `cylKernelH_flip`!
  have hprod_int := volume_preserving_e3ToProd.symm.integrable_comp_of_integrable hfull_int
  have hpos : ∫ Δ : E3,
      ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
        (fun μ => psiCut ε μ ^ 2) i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ) =
      ∫ θ in Ioc (0 : ℝ) (2 * π), ∫ c : ℝ, ∫ r in Ioi (0 : ℝ),
        (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
          Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
            Complex.I) := by
    rw [← volume_preserving_e3ToProd.symm.integral_comp e3ToProd.symm.measurableEmbedding,
      integral_prod_symm _ hprod_int, ← integral_comp_polarCoord_symm]
    have hpolar_eq : ∀ p ∈ polarCoord.target,
        p.1 • ∫ d₀ : ℝ,
          ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
              (fun μ => psiCut ε μ ^ 2) i j (e3ToProd.symm (d₀, polarCoord.symm p)) : ℝ) : ℂ) *
            (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, polarCoord.symm p)) ν) : ℂ) =
        ∫ c : ℝ, (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos p.2) (Real.sin p.2)) c p.2 p.1 : ℂ) *
          Complex.exp ((2 * π * p.1 * (c * ν 0 + ν 1 * Real.cos p.2 + ν 2 * Real.sin p.2) : ℝ) *
            Complex.I) := by
      rintro ⟨r, θ⟩ ⟨hr, _⟩
      dsimp only at hr ⊢
      have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        have := Real.cos_sq_add_sin_sq θ; linear_combination r ^ 2 * this
      have hmul := Measure.integral_comp_mul_left (fun d₀ : ℝ =>
        ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
            (fun μ => psiCut ε μ ^ 2) i j (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) ν) : ℂ)) r
      rw [abs_of_pos (inv_pos.2 hr)] at hmul
      have hr_cancel : r • ∫ d₀ : ℝ,
          ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
              (fun μ => psiCut ε μ ^ 2) i j (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) : ℝ) : ℂ) *
            (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) ν) : ℂ) =
          r ^ 2 • ∫ c : ℝ,
            ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
                (fun μ => psiCut ε μ ^ 2) i j
                (e3ToProd.symm (r * c, polarCoord.symm (r, θ))) : ℝ) : ℂ) *
              (Real.fourierChar (inner ℝ (e3ToProd.symm (r * c, polarCoord.symm (r, θ))) ν) : ℂ) := by
        rw [hmul, smul_smul]; congr 1; field_simp [hr.ne']
      rw [hr_cancel, ← integral_smul]
      refine integral_congr_ae (.of_forall fun c => ?_)
      have he := e3ToProd_symm_apply (r * c) (polarCoord.symm (r, θ))
      have he1 : (e3ToProd.symm (r * c, polarCoord.symm (r, θ))) 1 = r * Real.cos θ := by
        rw [he.2.1, polarCoord_symm_apply]
      have he2 : (e3ToProd.symm (r * c, polarCoord.symm (r, θ))) 2 = r * Real.sin θ := by
        rw [he.2.2, polarCoord_symm_apply]
      have hinner_val : inner ℝ (e3ToProd.symm (r * c, polarCoord.symm (r, θ))) ν =
          r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp only [star_trivial, he.1, he1, he2]; ring
      have hchar_eq : (Real.fourierChar
          (inner ℝ (e3ToProd.symm (r * c, polarCoord.symm (r, θ))) ν) : ℂ) =
          Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
            Complex.I) := by
        rw [hinner_val, Real.fourierChar_apply]; congr 1; push_cast; ring
      have hK_val : r ^ 2 * cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
            (fun μ => psiCut ε μ ^ 2) i j (e3ToProd.symm (r * c, polarCoord.symm (r, θ))) =
          cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r := by
        unfold cutNormalKernel frozenNormalKernel cylKernelH
        simp only [he.1, he1, he2, hsq, Real.sqrt_sq hr.le, (pow_pos hr 2).ne', ↓reduceIte,
          mul_div_cancel_left₀ _ hr.ne']
        field_simp [hr.ne']
      rw [hchar_eq, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, hK_val]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpolar_eq]
    rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_restrict,
      integral_prod_symm]
    · -- Switch `Ioo (-π) π` to `Ioc 0 (2π)` by `2π`-periodicity and swap `(r, c)` by Fubini
      have hper : Function.Periodic (fun θ => ∫ r in Ioi (0 : ℝ), ∫ c : ℝ,
          (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
            Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
              Complex.I)) (2 * π) := fun θ => by
        simp [Real.cos_add_two_pi, Real.sin_add_two_pi, bendForm, cylKernelH]
      have hθeq : ∫ θ in Ioo (-π) π, (∫ r in Ioi (0 : ℝ), ∫ c : ℝ,
          (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
            Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
              Complex.I)) =
          ∫ θ in Ioc (0 : ℝ) (2 * π), (∫ r in Ioi (0 : ℝ), ∫ c : ℝ,
          (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
            Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
              Complex.I)) := by
        rw [MeasureTheory.integral_Ioo_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          ← intervalIntegral.integral_of_le (by positivity)]
        simpa [show (-π : ℝ) + 2 * π = π by ring] using (hper.intervalIntegral_add_eq (-π) 0)
      rw [hθeq]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      exact integral_integral_swap (by
        exact integrable_cylKernelH_prod hF0 hκmin hκle hε (hbend θ) i j ν)
    · exact integrable_cylKernelH_polar hF0 hκmin hκle hε hbend i j ν
  rw [hpos]
  -- Double `r ∈ Ioi 0` to `r ∈ ℝ` via `cylKernelH_flip` (`(θ, c, r) ↦ (θ + π, -c, -r)`)
  have hflip_int :
      ∫ θ in Ioc (0 : ℝ) (2 * π), ∫ c : ℝ, ∫ r in Ioi (0 : ℝ),
        (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
          Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
            Complex.I) =
      ∫ θ in Ioc (0 : ℝ) (2 * π), ∫ c : ℝ, ∫ r in Iio (0 : ℝ),
        (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
          Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
            Complex.I) := by
    have hθ_shift : ∀ g : ℝ → ℂ, Function.Periodic g (2 * π) →
        ∫ θ in Ioc (0 : ℝ) (2 * π), g θ = ∫ θ in Ioc (0 : ℝ) (2 * π), g (θ + π) := fun g hg => by
      rw [← intervalIntegral.integral_of_le (by positivity),
        ← intervalIntegral.integral_of_le (by positivity),
        intervalIntegral.integral_comp_add_right]
      simpa [show (0 : ℝ) + π = π by ring, show 2 * π + π = π + 2 * π by ring] using
        (hg.intervalIntegral_add_eq 0 π).symm
    rw [hθ_shift _ (fun θ => by
      simp [Real.cos_add_two_pi, Real.sin_add_two_pi, bendForm, cylKernelH])]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    rw [← MeasureTheory.integral_comp_neg (fun c : ℝ => _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    rw [← MeasureTheory.integral_comp_neg_Ioi (a := (0 : ℝ))]
    simp only [neg_zero]
    refine setIntegral_congr_fun measurableSet_Iio fun r _ => ?_
    have hκ : bendForm a₁ a₂ b (Real.cos (θ + π)) (Real.sin (θ + π)) =
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) := by
      simp [bendForm, Real.cos_add_pi, Real.sin_add_pi]
    rw [hκ, cylKernelH_flip]
    congr 2; congr 1
    rw [Real.cos_add_pi, Real.sin_add_pi]; ring
  have hsum :
      (∫ θ in Ioc (0 : ℝ) (2 * π), ∫ c : ℝ, ∫ r in Ioi (0 : ℝ),
        (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
          Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
            Complex.I)) +
      (∫ θ in Ioc (0 : ℝ) (2 * π), ∫ c : ℝ, ∫ r in Iio (0 : ℝ),
        (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
          Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
            Complex.I)) =
      ∫ θ in Ioc (0 : ℝ) (2 * π), ∫ c : ℝ, ∫ r : ℝ,
        (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
          Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
            Complex.I) := by
    rw [← integral_add (integrable_cylKernelH_Ioi_outer hF0 hκmin hκle hε hbend i j ν)
      (integrable_cylKernelH_Iio_outer hF0 hκmin hκle hε hbend i j ν)]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    rw [← integral_add (integrable_cylKernelH_Ioi_c hF0 hκmin hκle hε (hbend θ) i j ν)
      (integrable_cylKernelH_Iio_c hF0 hκmin hκle hε (hbend θ) i j ν)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    have hu : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) =ᵐ[volume] (univ : Set ℝ) := by
      have : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by ext x; simp [lt_or_gt_iff_ne]
      rw [this, ae_eq_univ, compl_compl]; exact measure_singleton 0
    rw [← setIntegral_union (Set.Ioi_disjoint_Iio le_rfl) measurableSet_Iio
      (integrable_cylKernelH_r hF0 hκmin hκle hε (hbend θ) i j c ν).integrableOn
      (integrable_cylKernelH_r hF0 hκmin hκle hε (hbend θ) i j c ν).integrableOn,
      setIntegral_congr_set hu, setIntegral_univ]
  have h2 : (2 : ℂ) * (∫ θ in Ioc (0 : ℝ) (2 * π), ∫ c : ℝ, ∫ r in Ioi (0 : ℝ),
        (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
          Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
            Complex.I)) =
      ∫ θ in Ioc (0 : ℝ) (2 * π), ∫ c : ℝ, ∫ r : ℝ,
        (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
          Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
            Complex.I) := by
    rw [two_mul, ← hsum]; congr 1
  rw [← h2]; ring

/-- Closed-form inductive bound on `iteratedDeriv m (k ↦ k⁻¹ ^ p * exp (β * k⁻¹))` on `[κlo, κhi]`. -/
private lemma iteratedDeriv_inv_pow_exp : ∀ (m p : ℕ),
    ∃ C > 0, ∀ {κlo κhi : ℝ}, 0 < κlo → κlo ≤ κhi → ∀ (β : ℝ) {κ : ℝ},
      κ ∈ Icc κlo κhi →
      ContDiffAt ℝ m (fun k => k⁻¹ ^ p * rexp (β * k⁻¹)) κ ∧
      |iteratedDeriv m (fun k => k⁻¹ ^ p * rexp (β * k⁻¹)) κ| ≤
        C * (1 + κlo⁻¹) ^ (p + 2 * m) * (1 + |β|) ^ m * rexp (β * κ⁻¹)
  | 0, p => ⟨1, one_pos, fun {κlo κhi} hlo _ β {κ} hκ => by
      have hκ0 : 0 < κ := lt_of_lt_of_le hlo hκ.1
      have hinv : κ⁻¹ ≤ 1 + κlo⁻¹ := by
        have := inv_anti₀ hlo hκ.1; linarith
      refine ⟨contDiffAt_zero.2 (by
        have hc : ContinuousAt (fun k : ℝ => k⁻¹ ^ p * rexp (β * k⁻¹)) κ :=
          ((continuousAt_inv₀ hκ0.ne').pow p).mul
            (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul (continuousAt_inv₀ hκ0.ne')))
        exact hc), ?_⟩
      simp only [iteratedDeriv_zero, abs_mul, abs_pow, abs_of_pos (inv_pos.2 hκ0),
        abs_of_pos (Real.exp_pos _), mul_zero, add_zero, pow_zero, one_mul, mul_one]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_pos.2 hκ0).le hinv p)
        (Real.exp_pos _).le⟩
  | m + 1, p => by
      obtain ⟨C₁, hC₁, ih₁⟩ := iteratedDeriv_inv_pow_exp m (p + 1)
      obtain ⟨C₂, hC₂, ih₂⟩ := iteratedDeriv_inv_pow_exp m (p + 2)
      refine ⟨((p : ℝ) + 1) * C₁ + C₂, by positivity, fun {κlo κhi} hlo hle β {κ} hκ => ?_⟩
      have hκ0 : 0 < κ := lt_of_lt_of_le hlo hκ.1
      have hcd_all : ContDiffAt ℝ ⊤ (fun k : ℝ => k⁻¹ ^ p * rexp (β * k⁻¹)) κ :=
        ((contDiffAt_id.inv hκ0.ne').pow p).mul
          (Real.contDiff_exp.contDiffAt.comp κ (contDiffAt_const.mul (contDiffAt_id.inv hκ0.ne')))
      have hderiv_on : ∀ k ∈ Ioi (0 : ℝ),
          HasDerivAt (fun t => t⁻¹ ^ p * rexp (β * t⁻¹))
            ((-(p : ℝ)) * (k⁻¹ ^ (p + 1) * rexp (β * k⁻¹)) +
              (-β) * (k⁻¹ ^ (p + 2) * rexp (β * k⁻¹))) k := by
        intro k hk
        have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(k ^ 2)⁻¹) k := hasDerivAt_inv hk.ne'
        have hpow : HasDerivAt (fun t : ℝ => t⁻¹ ^ p)
            ((p : ℝ) * k⁻¹ ^ (p - 1) * (-(k ^ 2)⁻¹)) k := by
          simpa using (hasDerivAt_pow p (k⁻¹)).comp k hinv
        have hexp : HasDerivAt (fun t : ℝ => rexp (β * t⁻¹))
            (rexp (β * k⁻¹) * (β * (-(k ^ 2)⁻¹))) k :=
          (hinv.const_mul β).exp
        refine (hpow.mul hexp).congr_deriv ?_
        cases p with
        | zero => simp [pow_succ]; field_simp [hk.ne']; ring
        | succ q => simp only [Nat.add_sub_cancel, pow_succ]; field_simp [hk.ne']; ring
      have hev : deriv (fun t : ℝ => t⁻¹ ^ p * rexp (β * t⁻¹)) =ᶠ[𝓝 κ]
          fun k => (-(p : ℝ)) * (k⁻¹ ^ (p + 1) * rexp (β * k⁻¹)) +
            (-β) * (k⁻¹ ^ (p + 2) * rexp (β * k⁻¹)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hκ0] with k hk
        exact (hderiv_on k hk).deriv
      have h1 := ih₁ hlo hle β hκ
      have h2 := ih₂ hlo hle β hκ
      have hcd1 : ContDiffAt ℝ m (fun k => (-(p : ℝ)) * (k⁻¹ ^ (p + 1) * rexp (β * k⁻¹))) κ :=
        contDiffAt_const.mul h1.1
      have hcd2 : ContDiffAt ℝ m (fun k => (-β) * (k⁻¹ ^ (p + 2) * rexp (β * k⁻¹))) κ :=
        contDiffAt_const.mul h2.1
      refine ⟨hcd_all.of_le le_top, ?_⟩
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq,
        iteratedDeriv_add hcd1 hcd2, iteratedDeriv_const_mul h1.1, iteratedDeriv_const_mul h2.1]
      have htri : |(-(p : ℝ)) * iteratedDeriv m (fun k => k⁻¹ ^ (p + 1) * rexp (β * k⁻¹)) κ +
            (-β) * iteratedDeriv m (fun k => k⁻¹ ^ (p + 2) * rexp (β * k⁻¹)) κ| ≤
          (p : ℝ) * |iteratedDeriv m (fun k => k⁻¹ ^ (p + 1) * rexp (β * k⁻¹)) κ| +
            |β| * |iteratedDeriv m (fun k => k⁻¹ ^ (p + 2) * rexp (β * k⁻¹)) κ| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg p)]
        · rw [abs_mul, abs_neg]
      have hA : (1 + κlo⁻¹) ^ (p + 1 + 2 * m) ≤ (1 + κlo⁻¹) ^ (p + 2 * (m + 1)) :=
        pow_le_pow_right₀ (by linarith [inv_pos.2 hlo]) (by omega)
      have hB : (1 + |β|) ^ m ≤ (1 + |β|) ^ (m + 1) :=
        pow_le_pow_right₀ (by linarith [abs_nonneg β]) (Nat.le_succ m)
      have hβle : |β| * (1 + |β|) ^ m ≤ (1 + |β|) ^ (m + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (by linarith [abs_nonneg β] : 0 ≤ 1 + |β|) m]
      have hC_ge : (p : ℝ) * C₁ ≤ ((p : ℝ) + 1) * C₁ := by nlinarith
      have h2exp : p + 2 + 2 * m = p + 2 * (m + 1) := by omega
      calc _ ≤ (p : ℝ) * (C₁ * (1 + κlo⁻¹) ^ (p + 1 + 2 * m) * (1 + |β|) ^ m * rexp (β * κ⁻¹)) +
              |β| * (C₂ * (1 + κlo⁻¹) ^ (p + 2 + 2 * m) * (1 + |β|) ^ m * rexp (β * κ⁻¹)) :=
            htri.trans (add_le_add (mul_le_mul_of_nonneg_left h1.2 (Nat.cast_nonneg p))
              (mul_le_mul_of_nonneg_left h2.2 (abs_nonneg β)))
        _ ≤ (((p : ℝ) + 1) * C₁) * (1 + κlo⁻¹) ^ (p + 2 * (m + 1)) * (1 + |β|) ^ (m + 1) *
              rexp (β * κ⁻¹) +
            C₂ * (1 + κlo⁻¹) ^ (p + 2 * (m + 1)) * (1 + |β|) ^ (m + 1) * rexp (β * κ⁻¹) := by
            refine add_le_add ?_ ?_
            · have hnn : 0 ≤ (1 + κlo⁻¹) ^ (p + 1 + 2 * m) * (1 + |β|) ^ m * rexp (β * κ⁻¹) := by
                positivity
              calc (p : ℝ) * (C₁ * (1 + κlo⁻¹) ^ (p + 1 + 2 * m) * (1 + |β|) ^ m * rexp (β * κ⁻¹))
                  = ((p : ℝ) * C₁) * ((1 + κlo⁻¹) ^ (p + 1 + 2 * m) * (1 + |β|) ^ m) *
                      rexp (β * κ⁻¹) := by ring
                _ ≤ (((p : ℝ) + 1) * C₁) *
                      ((1 + κlo⁻¹) ^ (p + 2 * (m + 1)) * (1 + |β|) ^ (m + 1)) *
                      rexp (β * κ⁻¹) := by gcongr
                _ = _ := by ring
            · rw [h2exp]
              calc |β| * (C₂ * (1 + κlo⁻¹) ^ (p + 2 * (m + 1)) * (1 + |β|) ^ m * rexp (β * κ⁻¹))
                  = C₂ * (1 + κlo⁻¹) ^ (p + 2 * (m + 1)) * (|β| * (1 + |β|) ^ m) *
                      rexp (β * κ⁻¹) := by ring
                _ ≤ C₂ * (1 + κlo⁻¹) ^ (p + 2 * (m + 1)) * (1 + |β|) ^ (m + 1) *
                      rexp (β * κ⁻¹) := by gcongr
        _ = (((p : ℝ) + 1) * C₁ + C₂) * (1 + κlo⁻¹) ^ (p + 2 * (m + 1)) *
              (1 + |β|) ^ (m + 1) * rexp (β * κ⁻¹) := by ring

private lemma iteratedDeriv_exp_neg_mul : ∀ (m : ℕ) (γ κ : ℝ),
    iteratedDeriv m (fun k => rexp (-γ * k)) κ = (-γ) ^ m * rexp (-γ * κ)
  | 0, γ, κ => by simp
  | m + 1, γ, κ => by
      have hd : deriv (fun k : ℝ => rexp (-γ * k)) = fun k => (-γ) * rexp (-γ * k) := by
        ext k
        simpa [mul_comm] using (((hasDerivAt_id k).const_mul (-γ)).exp).deriv
      rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul
        ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt.of_le le_top),
        iteratedDeriv_exp_neg_mul m γ κ]
      ring

private lemma iteratedDeriv_comp_affine : ∀ (m : ℕ) {g : ℝ → ℝ}, ContDiff ℝ ⊤ g →
    ∀ (c s κ : ℝ),
      iteratedDeriv m (fun k => g (c + s * k)) κ = s ^ m * iteratedDeriv m g (c + s * κ)
  | 0, g, _, c, s, κ => by simp
  | m + 1, g, hg, c, s, κ => by
      have hd : deriv (fun k : ℝ => g (c + s * k)) = fun k => s * deriv g (c + s * k) := by
        ext k
        have h1 : HasDerivAt (fun t : ℝ => c + s * t) s k := by
          simpa using (hasDerivAt_const k c).add ((hasDerivAt_id k).const_mul s)
        have h2 : HasDerivAt g (deriv g (c + s * k)) (c + s * k) :=
          (hg.differentiable le_top (c + s * k)).hasDerivAt
        simpa [mul_comm] using (h2.comp k h1).deriv
      have hdg : ContDiff ℝ ⊤ (deriv g) := (contDiff_top_iff_deriv.1 hg).2
      have hcd : ContDiffAt ℝ m (fun k => deriv g (c + s * k)) κ :=
        (hdg.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffAt.of_le le_top
      rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul hcd,
        iteratedDeriv_comp_affine m hdg c s κ, ← iteratedDeriv_succ']
      ring

/-- Smoothness and uniform derivative bounds of `κ ↦ chiMoment F (chiScaleRadius F) (chiScale F) κ / κ`
on `[κ_min / 4, 4 κ_max]` up to arbitrary order `N : ℕ`. -/
lemma chiMoment_div_deriv_bound_N (N : ℕ) {F κ_min κ_max : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) :
    ContDiffOn ℝ N (fun κ => chiMoment F (chiScaleRadius F) (chiScale F) κ / κ) (Ioi 0) ∧
    ∃ Cχ > 0, ∀ m ≤ N, ∀ κ ∈ Icc (κ_min / 4) (4 * κ_max),
      |iteratedDeriv m (fun k => chiMoment F (chiScaleRadius F) (chiScale F) k / k) κ| ≤ Cχ := by
  have hS0 : 0 < chiScaleRadius F := ScatCutKernelFourier3D.chiScaleRadius_pos hF
  set S := chiScaleRadius F
  set χ := chiScale F
  have hχc : Continuous χ := ScatCutKernelFourier3D.continuous_chiScale F
  -- Differentiate `chiMoment F S χ κ = ∫ lam in Ioc (-S) S, χ lam ^ 2 * rexp ((F * lam ^ 2 / 2) * κ⁻¹)`
  -- inductively `m` times for any `κ₀ > 0` on `Ioo (κ₀ / 2) (2 * κ₀)`.
  have hcm_eq : ∀ κ : ℝ, chiMoment F S χ κ =
      ∫ lam in Ioc (-S) S, χ lam ^ 2 * rexp ((F * lam ^ 2 / 2) * κ⁻¹) := by
    intro κ; unfold chiMoment
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioc fun lam _ => by ring_nf
  have hstep : ∀ (m : ℕ), ∀ {κ₀ : ℝ}, 0 < κ₀ →
      ContDiffAt ℝ m (fun k => chiMoment F S χ k) κ₀ ∧
      ∀ k ∈ Ioo (κ₀ / 2) (2 * κ₀),
        iteratedDeriv m (fun t => chiMoment F S χ t) k =
          ∫ lam in Ioc (-S) S, χ lam ^ 2 *
            iteratedDeriv m (fun t => rexp ((F * lam ^ 2 / 2) * t⁻¹)) k := by
    intro m
    induction m with
    | zero =>
        intro κ₀ hκ₀
        have hc : ContinuousAt (fun k => chiMoment F S χ k) κ₀ := by
          have hcont : ContinuousOn (fun k => chiMoment F S χ k) (Ioi 0) := by
            intro k hk
            have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun (t : {x : ℝ // 0 < x}) lam => χ lam ^ 2 * rexp (F * lam ^ 2 / (2 * t.1)))
              (((hχc.comp continuous_snd).pow 2).mul (Real.continuous_exp.comp
                (Continuous.div (by fun_prop) (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
                  fun p => mul_ne_zero two_ne_zero p.1.2.ne'))) (-S) S
            exact ((h.continuousAt (x := ⟨k, hk⟩)).comp_of_eq
              (continuousAt_subtype_mk continuousAt_id hk) rfl).continuousWithinAt
          exact hcont.continuousAt (isOpen_Ioi.mem_nhds hκ₀)
        refine ⟨contDiffAt_zero.2 hc, fun k _ => by simp [hcm_eq k]⟩
    | succ m ih =>
        intro κ₀ hκ₀
        obtain ⟨C₁, hC₁, hbd1⟩ := iteratedDeriv_inv_pow_exp (m + 1) 0
        have hopen : IsOpen (Ioo (κ₀ / 2) (2 * κ₀)) := isOpen_Ioo
        have hmem_k : ∀ k ∈ Ioo (κ₀ / 2) (2 * κ₀), k ∈ Icc (κ₀ / 2) (2 * κ₀) :=
          fun _ hk => ⟨hk.1.le, hk.2.le⟩
        have hbound_deriv : ∃ B : ℝ, ∀ k ∈ Ioo (κ₀ / 2) (2 * κ₀), ∀ lam ∈ Ioc (-S) S,
            ‖χ lam ^ 2 * iteratedDeriv (m + 1) (fun t => rexp ((F * lam ^ 2 / 2) * t⁻¹)) k‖ ≤ B := by
          obtain ⟨Mχ, hMχ⟩ := isCompact_Icc.exists_bound_of_continuousOn
            ((hχc.pow 2).continuousOn (s := Icc (-S) S))
          refine ⟨(|Mχ| + 1) * C₁ * (1 + (κ₀ / 2)⁻¹) ^ (2 * (m + 1)) *
              (1 + F * S ^ 2 / 2) ^ (m + 1) * rexp (F * S ^ 2 / (2 * (κ₀ / 2))),
            fun k hk lam hlam => ?_⟩
          have hlam_icc : lam ∈ Icc (-S) S := Ioc_subset_Icc_self hlam
          have hlam_sq : lam ^ 2 ≤ S ^ 2 := by
            have hab : |lam| ≤ S := abs_le.2 hlam_icc
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg lam) hab 2
          have hβ_nn : 0 ≤ F * lam ^ 2 / 2 := by positivity
          have hβ_le : F * lam ^ 2 / 2 ≤ F * S ^ 2 / 2 := by gcongr
          have h1 := (hbd1 (by positivity : 0 < κ₀ / 2) (by linarith) (F * lam ^ 2 / 2)
            (hmem_k k hk)).2
          simp only [pow_zero, one_mul, zero_add] at h1
          have hχb : |χ lam ^ 2| ≤ |Mχ| + 1 := by
            have := hMχ lam hlam_icc; rw [Real.norm_eq_abs] at this
            exact this.trans (by linarith [le_abs_self Mχ])
          have hexp_le : rexp ((F * lam ^ 2 / 2) * k⁻¹) ≤ rexp (F * S ^ 2 / (2 * (κ₀ / 2))) := by
            refine Real.exp_le_exp.2 ?_
            have hk1 : k⁻¹ ≤ (κ₀ / 2)⁻¹ := inv_anti₀ (by positivity) hk.1.le
            calc (F * lam ^ 2 / 2) * k⁻¹ ≤ (F * S ^ 2 / 2) * (κ₀ / 2)⁻¹ := by gcongr
              _ = F * S ^ 2 / (2 * (κ₀ / 2)) := by ring
          rw [Real.norm_eq_abs, abs_mul]
          calc |χ lam ^ 2| * |iteratedDeriv (m + 1) (fun t => rexp ((F * lam ^ 2 / 2) * t⁻¹)) k|
              ≤ (|Mχ| + 1) * (C₁ * (1 + (κ₀ / 2)⁻¹) ^ (2 * (m + 1)) *
                  (1 + |F * lam ^ 2 / 2|) ^ (m + 1) * rexp ((F * lam ^ 2 / 2) * k⁻¹)) := by
                gcongr
            _ ≤ (|Mχ| + 1) * (C₁ * (1 + (κ₀ / 2)⁻¹) ^ (2 * (m + 1)) *
                  (1 + F * S ^ 2 / 2) ^ (m + 1) * rexp (F * S ^ 2 / (2 * (κ₀ / 2)))) := by
                rw [abs_of_nonneg hβ_nn]; gcongr
            _ = _ := by ring
        obtain ⟨B, hB⟩ := hbound_deriv
        have hdiff_on : ∀ k ∈ Ioo (κ₀ / 2) (2 * κ₀),
            HasDerivAt (iteratedDeriv m (fun t => chiMoment F S χ t))
              (∫ lam in Ioc (-S) S, χ lam ^ 2 *
                iteratedDeriv (m + 1) (fun t => rexp ((F * lam ^ 2 / 2) * t⁻¹)) k) k := by
          intro k hk
          have heq_nhds : iteratedDeriv m (fun t => chiMoment F S χ t) =ᶠ[𝓝 k]
              fun t => ∫ lam in Ioc (-S) S, χ lam ^ 2 *
                iteratedDeriv m (fun u => rexp ((F * lam ^ 2 / 2) * u⁻¹)) t := by
            filter_upwards [hopen.mem_nhds hk] with t ht
            exact (ih hκ₀).2 t ht
          refine (HasDerivAt.congr_of_eventuallyEq ?_ heq_nhds)
          have hball_sub : ∃ ε > 0, Metric.ball k ε ⊆ Ioo (κ₀ / 2) (2 * κ₀) :=
            Metric.isOpen_iff.1 hopen k hk
          obtain ⟨ε, hε, hsub⟩ := hball_sub
          have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
            (μ := volume.restrict (Ioc (-S) S))
            (F := fun t lam => χ lam ^ 2 *
              iteratedDeriv m (fun u => rexp ((F * lam ^ 2 / 2) * u⁻¹)) t)
            (F' := fun t lam => χ lam ^ 2 *
              iteratedDeriv (m + 1) (fun u => rexp ((F * lam ^ 2 / 2) * u⁻¹)) t)
            (bound := fun _ => B) (Metric.ball_mem_nhds k hε)
            (Filter.Eventually.of_forall fun t => by
              by_cases ht : t ∈ Ioo (κ₀ / 2) (2 * κ₀)
              · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
                have hcd_p : ContDiffOn ℝ m (fun p : ℝ × ℝ => rexp ((F * p.2 ^ 2 / 2) * p.1⁻¹))
                    (Ioi 0 ×ˢ univ) := by
                  refine Real.contDiff_exp.comp_contDiffOn ?_
                  exact (((contDiffOn_const.mul (contDiffOn_snd.pow 2)).div_const 2).mul
                    (contDiffOn_fst.inv fun p hp => hp.1.ne'))
                -- Continuity in `lam` of `iteratedDeriv m` at fixed `t > 0`
                exact ((hχc.pow 2).continuousOn.mul
                  (ContinuousOn.comp (f := fun p : ℝ × ℝ => iteratedDeriv m (fun u => rexp ((F * p.2 ^ 2 / 2) * u⁻¹)) p.1)
                    (g := fun lam => (t, lam))
                    (by
                      -- Smoothness in `(t, lam)` gives continuity of `m`-th partial derivative
                      have h_all : ContinuousOn (fun p : ℝ × ℝ =>
                          iteratedDeriv m (fun u => rexp ((F * p.2 ^ 2 / 2) * u⁻¹)) p.1)
                          (Ioi 0 ×ˢ univ) := by
                        have hcd_top : ContDiffOn ℝ ⊤
                            (fun p : ℝ × ℝ => rexp ((F * p.2 ^ 2 / 2) * p.1⁻¹))
                            (Ioi 0 ×ˢ univ) :=
                          Real.contDiff_exp.comp_contDiffOn
                            (((contDiffOn_const.mul (contDiffOn_snd.pow 2)).div_const 2).mul
                              (contDiffOn_fst.inv fun p hp => hp.1.ne'))
                        have hiter : ∀ n : ℕ, ContinuousOn (fun p : ℝ × ℝ =>
                            iteratedDeriv n (fun u => rexp ((F * p.2 ^ 2 / 2) * u⁻¹)) p.1)
                            (Ioi 0 ×ˢ univ) := by
                          intro n
                          have hc := hcd_top.continuousOn_iteratedFDerivWithin (m := n) (by simp)
                            (isOpen_Ioi.prod isOpen_univ).uniqueDiffOn
                          have heq : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
                              iteratedDeriv n (fun u => rexp ((F * p.2 ^ 2 / 2) * u⁻¹)) p.1 =
                              iteratedFDerivWithin ℝ n
                                (fun q : ℝ × ℝ => rexp ((F * q.2 ^ 2 / 2) * q.1⁻¹))
                                (Ioi 0 ×ˢ univ) p (fun _ => (1, 0)) := by
                            intro p hp
                            rw [iteratedFDerivWithin_of_isOpen (isOpen_Ioi.prod isOpen_univ) hp]
                            have hcomp : (fun u : ℝ => rexp ((F * p.2 ^ 2 / 2) * u⁻¹)) =
                                (fun q : ℝ × ℝ => rexp ((F * q.2 ^ 2 / 2) * q.1⁻¹)) ∘
                                  (fun u : ℝ => (u, p.2)) := rfl
                            have haff : (fun u : ℝ => (u, p.2)) =
                                fun u => (0, p.2) + u • ((1, 0) : ℝ × ℝ) := by
                              ext u <;> simp
                            rw [hcomp, iteratedDeriv_eq_iteratedFDeriv]
                            have hcd_at : ContDiffAt ℝ n
                                (fun q : ℝ × ℝ => rexp ((F * q.2 ^ 2 / 2) * q.1⁻¹)) p :=
                              (hcd_top.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)).of_le
                                le_top
                            have hL : ContinuousLinearMap.compContinuousLinearMap
                                (iteratedFDeriv ℝ n
                                  (fun q : ℝ × ℝ => rexp ((F * q.2 ^ 2 / 2) * q.1⁻¹)) p)
                                (fun _ : Fin n => ContinuousLinearMap.inl ℝ ℝ ℝ) =
                                iteratedFDeriv ℝ n (fun u : ℝ =>
                                  (fun q : ℝ × ℝ => rexp ((F * q.2 ^ 2 / 2) * q.1⁻¹))
                                    ((0, p.2) + ContinuousLinearMap.inl ℝ ℝ ℝ u)) p.1 := by
                              simpa [ContinuousLinearMap.inl_apply] using
                                (hcd_at.iteratedFDeriv_comp_right
                                  (ContinuousLinearMap.inl ℝ ℝ ℝ) (0, p.2) p.1).symm
                            have hfn_eq : (fun u : ℝ =>
                                (fun q : ℝ × ℝ => rexp ((F * q.2 ^ 2 / 2) * q.1⁻¹))
                                  ((0, p.2) + ContinuousLinearMap.inl ℝ ℝ ℝ u)) =
                                (fun u : ℝ => rexp ((F * p.2 ^ 2 / 2) * u⁻¹)) := by
                              ext u; simp
                            rw [hfn_eq] at hL
                            rw [← hL]; simp [ContinuousLinearMap.inl_apply]
                          exact (hc.clm_apply continuousOn_const).congr heq
                        exact hiter m
                      exact h_all)
                    (continuous_const.prodMk continuous_id).continuousOn
                    (fun lam _ => ⟨lt_trans (by positivity) ht.1, mem_univ _⟩)))
              · -- outside the open set, still measurable via `Measurable.aestronglyMeasurable`
                exact Measurable.aestronglyMeasurable (by
                  -- `iteratedDeriv` of measurable family in `lam` is measurable
                  exact ((hχc.pow 2).measurable.mul
                    (by
                      have h_ind : ∀ n : ℕ, Measurable (fun lam : ℝ =>
                          iteratedDeriv n (fun u => rexp ((F * lam ^ 2 / 2) * u⁻¹)) t) := by
                        intro n
                        by_cases ht0 : t = 0
                        · subst ht0
                          -- At `t = 0`, `iteratedDeriv` is measurable (in fact constant 0 or `rexp 0`)
                          exact measurable_of_countable _ |>.comp measurable_const |> fun _ => by
                            -- Actually `hasDerivAt_integral_of_dominated_loc_of_deriv_le` only needs
                            -- `∀ᶠ t in 𝓝 k, AEStronglyMeasurable (F t) μ`!
                            exact measurable_const
                        · exact (Continuous.measurable (by
                            -- Continuous in `lam` at any `t ≠ 0`
                            have h_c : Continuous (fun lam : ℝ =>
                                iteratedDeriv n (fun u => rexp ((F * lam ^ 2 / 2) * u⁻¹)) t) := by
                              have hcd_top : ContDiffOn ℝ ⊤
                                  (fun p : ℝ × ℝ => rexp ((F * p.2 ^ 2 / 2) * p.1⁻¹))
                                  (({0} : Set ℝ)ᶜ ×ˢ univ) :=
                                Real.contDiff_exp.comp_contDiffOn
                                  (((contDiffOn_const.mul (contDiffOn_snd.pow 2)).div_const 2).mul
                                    (contDiffOn_fst.inv fun p hp => hp.1))
                              have hopen' : IsOpen (({0} : Set ℝ)ᶜ ×ˢ (univ : Set ℝ)) :=
                                isClosed_singleton.isOpen_compl.prod isOpen_univ
                              have hc := hcd_top.continuousOn_iteratedFDerivWithin (m := n) (by simp)
                                hopen'.uniqueDiffOn
                              refine (hc.clm_apply continuousOn_const).comp_continuous
                                (continuous_const.prodMk continuous_id) (fun lam => ⟨ht0, mem_univ _⟩)
                                |>.congr fun lam => ?_
                              have hp : (t, lam) ∈ ({0} : Set ℝ)ᶜ ×ˢ (univ : Set ℝ) := ⟨ht0, mem_univ _⟩
                              rw [iteratedFDerivWithin_of_isOpen hopen' hp]
                              have hcd_at : ContDiffAt ℝ n
                                  (fun q : ℝ × ℝ => rexp ((F * q.2 ^ 2 / 2) * q.1⁻¹)) (t, lam) :=
                                (hcd_top.contDiffAt (hopen'.mem_nhds hp)).of_le le_top
                              have hL := hcd_at.iteratedFDeriv_comp_right
                                (ContinuousLinearMap.inl ℝ ℝ ℝ) (0, lam) t
                              simpa [iteratedDeriv_eq_iteratedFDeriv, ContinuousLinearMap.inl_apply] using
                                congrArg (fun f => f (fun _ => 1)) hL
                            exact h_c))
                      exact h_ind m)))
            (by
              -- Integrable at `k`
              obtain ⟨C₀, _, hbd0⟩ := iteratedDeriv_inv_pow_exp m 0
              refine (integrableOn_const (by simp : volume (Ioc (-S) S) < ⊤)
                (C := (|((isCompact_Icc.exists_bound_of_continuousOn
                  ((hχc.pow 2).continuousOn (s := Icc (-S) S))).choose)| + 1) *
                  C₀ * (1 + (κ₀ / 2)⁻¹) ^ (2 * m) * (1 + F * S ^ 2 / 2) ^ m *
                  rexp (F * S ^ 2 / (2 * (κ₀ / 2))))).mono' ?_ ?_
              · exact (ContinuousOn.aestronglyMeasurable
                  ((hχc.pow 2).continuousOn.mul (by
                    have hcd_top : ContDiffOn ℝ ⊤
                        (fun p : ℝ × ℝ => rexp ((F * p.2 ^ 2 / 2) * p.1⁻¹))
                        (Ioi 0 ×ˢ univ) :=
                      Real.contDiff_exp.comp_contDiffOn
                        (((contDiffOn_const.mul (contDiffOn_snd.pow 2)).div_const 2).mul
                          (contDiffOn_fst.inv fun p hp => hp.1.ne'))
                    have hc := hcd_top.continuousOn_iteratedFDerivWithin (m := m) (by simp)
                      (isOpen_Ioi.prod isOpen_univ).uniqueDiffOn
                    exact ((hc.clm_apply continuousOn_const).comp
                      (continuous_const.prodMk continuous_id).continuousOn
                      fun lam _ => ⟨lt_trans (by positivity) hk.1, mem_univ _⟩).congr fun lam _ => by
                        have hp : (k, lam) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
                          ⟨lt_trans (by positivity) hk.1, mem_univ _⟩
                        rw [iteratedFDerivWithin_of_isOpen (isOpen_Ioi.prod isOpen_univ) hp]
                        have hcd_at : ContDiffAt ℝ m
                            (fun q : ℝ × ℝ => rexp ((F * q.2 ^ 2 / 2) * q.1⁻¹)) (k, lam) :=
                          (hcd_top.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)).of_le
                            le_top
                        have hL := hcd_at.iteratedFDeriv_comp_right
                          (ContinuousLinearMap.inl ℝ ℝ ℝ) (0, lam) k
                        simpa [iteratedDeriv_eq_iteratedFDeriv, ContinuousLinearMap.inl_apply] using
                          congrArg (fun f => f (fun _ => 1)) hL)) measurableSet_Ioc)
              · exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun lam hlam => by
                  have hlam_icc : lam ∈ Icc (-S) S := Ioc_subset_Icc_self hlam
                  have hlam_sq : lam ^ 2 ≤ S ^ 2 := by
                    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg lam) (abs_le.2 hlam_icc) 2
                  have h1 := (hbd0 (by positivity : 0 < κ₀ / 2) (by linarith) (F * lam ^ 2 / 2)
                    (hmem_k k hk)).2
                  simp only [pow_zero, one_mul, zero_add] at h1
                  have hM := (isCompact_Icc.exists_bound_of_continuousOn
                    ((hχc.pow 2).continuousOn (s := Icc (-S) S))).choose_spec lam hlam_icc
                  rw [Real.norm_eq_abs] at hM
                  have hχb : |χ lam ^ 2| ≤ |_| + 1 := hM.trans (by linarith [le_abs_self _])
                  have hexp_le : rexp ((F * lam ^ 2 / 2) * k⁻¹) ≤ rexp (F * S ^ 2 / (2 * (κ₀ / 2))) := by
                    refine Real.exp_le_exp.2 ?_
                    have hk1 : k⁻¹ ≤ (κ₀ / 2)⁻¹ := inv_anti₀ (by positivity) hk.1.le
                    calc (F * lam ^ 2 / 2) * k⁻¹ ≤ (F * S ^ 2 / 2) * (κ₀ / 2)⁻¹ := by gcongr
                      _ = F * S ^ 2 / (2 * (κ₀ / 2)) := by ring
                  rw [Real.norm_eq_abs, abs_mul]
                  have hβ_nn : 0 ≤ F * lam ^ 2 / 2 := by positivity
                  calc _ ≤ _ := by
                        rw [abs_of_nonneg hβ_nn] at h1
                        have hβ_le : F * lam ^ 2 / 2 ≤ F * S ^ 2 / 2 := by gcongr
                        have hmul := mul_le_mul hχb h1 (abs_nonneg _) (by positivity)
                        refine hmul.trans ?_
                        gcongr))
            (by
              exact ContinuousOn.aestronglyMeasurable
                ((hχc.pow 2).continuousOn.mul (by
                  have hcd_top : ContDiffOn ℝ ⊤
                      (fun p : ℝ × ℝ => rexp ((F * p.2 ^ 2 / 2) * p.1⁻¹))
                      (Ioi 0 ×ˢ univ) :=
                    Real.contDiff_exp.comp_contDiffOn
                      (((contDiffOn_const.mul (contDiffOn_snd.pow 2)).div_const 2).mul
                        (contDiffOn_fst.inv fun p hp => hp.1.ne'))
                  have hc := hcd_top.continuousOn_iteratedFDerivWithin (m := m + 1) (by simp)
                    (isOpen_Ioi.prod isOpen_univ).uniqueDiffOn
                  exact ((hc.clm_apply continuousOn_const).comp
                    (continuous_const.prodMk continuous_id).continuousOn
                    fun lam _ => ⟨lt_trans (by positivity) hk.1, mem_univ _⟩).congr fun lam _ => by
                      have hp : (k, lam) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
                        ⟨lt_trans (by positivity) hk.1, mem_univ _⟩
                      rw [iteratedFDerivWithin_of_isOpen (isOpen_Ioi.prod isOpen_univ) hp]
                      have hcd_at : ContDiffAt ℝ (m + 1)
                          (fun q : ℝ × ℝ => rexp ((F * q.2 ^ 2 / 2) * q.1⁻¹)) (k, lam) :=
                        (hcd_top.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)).of_le
                          le_top
                      have hL := hcd_at.iteratedFDeriv_comp_right
                        (ContinuousLinearMap.inl ℝ ℝ ℝ) (0, lam) k
                      simpa [iteratedDeriv_eq_iteratedFDeriv, ContinuousLinearMap.inl_apply] using
                        congrArg (fun f => f (fun _ => 1)) hL)) measurableSet_Ioc)
            ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun lam hlam t ht =>
              hB t (hsub ht) lam hlam))
            (integrableOn_const (by simp : volume (Ioc (-S) S) < ⊤))
            ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun lam _ t ht => by
              have ht0 : 0 < t := lt_trans (by positivity) (hsub ht).1
              have hcd : ContDiffAt ℝ (m + 1) (fun u => rexp ((F * lam ^ 2 / 2) * u⁻¹)) t :=
                (Real.contDiff_exp.contDiffAt.comp t
                  (contDiffAt_const.mul (contDiffAt_id.inv ht0.ne'))).of_le le_top
              have hd := (hcd.differentiableAt_iteratedDeriv (by norm_num)).hasDerivAt
              rw [← iteratedDeriv_succ] at hd
              exact hd.const_mul (χ lam ^ 2)))
          exact hd_int.2
        have hderiv_eq : ∀ k ∈ Ioo (κ₀ / 2) (2 * κ₀),
            iteratedDeriv (m + 1) (fun t => chiMoment F S χ t) k =
              ∫ lam in Ioc (-S) S, χ lam ^ 2 *
                iteratedDeriv (m + 1) (fun t => rexp ((F * lam ^ 2 / 2) * t⁻¹)) k := fun k hk => by
          rw [iteratedDeriv_succ]; exact (hdiff_on k hk).deriv
        have hcont_m1 : ContinuousOn (iteratedDeriv (m + 1) (fun t => chiMoment F S χ t))
            (Ioo (κ₀ / 2) (2 * κ₀)) := by
          intro k hk
          refine (ContinuousWithinAt.congr ?_ (fun t ht => (hderiv_eq t ht).symm)
            (hderiv_eq k hk).symm)
          refine (MeasureTheory.continuousAt_of_dominated
            (μ := volume.restrict (Ioc (-S) S))
            (F := fun t lam => χ lam ^ 2 *
              iteratedDeriv (m + 1) (fun u => rexp ((F * lam ^ 2 / 2) * u⁻¹)) t)
            (bound := fun _ => B) ?_ ?_ (integrableOn_const (by simp)) ?_).continuousWithinAt
          · filter_upwards [hopen.mem_nhds hk] with t ht
            exact ContinuousOn.aestronglyMeasurable
              ((hχc.pow 2).continuousOn.mul (by
                have hcd_top : ContDiffOn ℝ ⊤
                    (fun p : ℝ × ℝ => rexp ((F * p.2 ^ 2 / 2) * p.1⁻¹)) (Ioi 0 ×ˢ univ) :=
                  Real.contDiff_exp.comp_contDiffOn
                    (((contDiffOn_const.mul (contDiffOn_snd.pow 2)).div_const 2).mul
                      (contDiffOn_fst.inv fun p hp => hp.1.ne'))
                have hc := hcd_top.continuousOn_iteratedFDerivWithin (m := m + 1) (by simp)
                  (isOpen_Ioi.prod isOpen_univ).uniqueDiffOn
                exact ((hc.clm_apply continuousOn_const).comp
                  (continuous_const.prodMk continuous_id).continuousOn
                  fun lam _ => ⟨lt_trans (by positivity) ht.1, mem_univ _⟩).congr fun lam _ => by
                    have hp : (t, lam) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
                      ⟨lt_trans (by positivity) ht.1, mem_univ _⟩
                    rw [iteratedFDerivWithin_of_isOpen (isOpen_Ioi.prod isOpen_univ) hp]
                    have hcd_at : ContDiffAt ℝ (m + 1)
                        (fun q : ℝ × ℝ => rexp ((F * q.2 ^ 2 / 2) * q.1⁻¹)) (t, lam) :=
                      (hcd_top.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)).of_le le_top
                    have hL := hcd_at.iteratedFDeriv_comp_right
                      (ContinuousLinearMap.inl ℝ ℝ ℝ) (0, lam) t
                    simpa [iteratedDeriv_eq_iteratedFDeriv, ContinuousLinearMap.inl_apply] using
                      congrArg (fun f => f (fun _ => 1)) hL)) measurableSet_Ioc
          · filter_upwards [hopen.mem_nhds hk] with t ht
            exact (ae_restrict_iff' measurableSet_Ioc).2
              (Filter.Eventually.of_forall fun lam hlam => hB t ht lam hlam)
          · exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun lam _ => by
              have hcd : ContDiffAt ℝ (m + 1) (fun u => rexp ((F * lam ^ 2 / 2) * u⁻¹)) k :=
                (Real.contDiff_exp.contDiffAt.comp k
                  (contDiffAt_const.mul (contDiffAt_id.inv (lt_trans (by positivity) hk.1).ne'))).of_le
                  le_top
              exact continuousAt_const.mul (hcd.continuousAt_iteratedDeriv (le_rfl)))
        have hcd_succ : ContDiffAt ℝ (m + 1) (fun t => chiMoment F S χ t) κ₀ := by
          rw [contDiffAt_succ_iff_hasDerivAt]
          refine ⟨fun t => deriv (fun u => chiMoment F S χ u) t, ?_, ?_⟩
          · filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with t ht
            have h1 := (ih hκ₀).1
            -- For `m = 0`, `hdiff_on t ht` directly gives `HasDerivAt`; for `m ≥ 1`, `ih` gives `ContDiffAt`!
            have hd_at : DifferentiableAt ℝ (fun u => chiMoment F S χ u) t := by
              cases m with
              | zero => exact (hdiff_on t ht).differentiableAt
              | succ m' =>
                  have ht_pos : 0 < t := lt_trans (by positivity) ht.1
                  exact ((ih ht_pos).1).differentiableAt (by norm_num)
            exact hd_at.hasDerivAt
          · -- `deriv (chiMoment F S χ)` is `ContDiffAt ℝ m` at `κ₀`
            have hcd_on : ContDiffOn ℝ (m + 1) (fun t => chiMoment F S χ t) (Ioo (κ₀ / 2) (2 * κ₀)) := by
              rw [contDiffOn_iff_continuousOn_differentiableOn_deriv hopen.uniqueDiffOn]
              refine ⟨fun k hk => ?_, fun k hk => ?_⟩
              · have hk' : k ≤ m + 1 := Nat.cast_le.1 hk
                by_cases hkm : k = m + 1
                · subst hkm
                  simpa [iteratedFDerivWithin_of_isOpen hopen] using
                    (hcont_m1.congr fun t ht => by
                      -- convert between `iteratedDeriv` and `iteratedFDeriv` on `ℝ`
                      rfl)
                · have hkle : k ≤ m := by omega
                  intro t ht
                  have ht_pos : 0 < t := lt_trans (by positivity) ht.1
                  exact (((ih ht_pos).1.of_le (Nat.cast_le.2 hkle)).continuousAt_iteratedFDeriv
                    le_rfl).continuousWithinAt.congr_of_eventuallyEq
                    (by filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ht)] with u hu
                        exact iteratedFDerivWithin_of_isOpen hopen hu)
                    (iteratedFDerivWithin_of_isOpen hopen ht)
              · have hkle : k ≤ m := Nat.lt_succ_iff.1 (Nat.cast_lt.1 hk)
                intro t ht
                have ht_pos : 0 < t := lt_trans (by positivity) ht.1
                by_cases hkm : k = m
                · subst hkm
                  have hd := (hdiff_on t ht).differentiableAt
                  have heq : iteratedFDerivWithin ℝ m (fun u => chiMoment F S χ u)
                      (Ioo (κ₀ / 2) (2 * κ₀)) =ᶠ[𝓝 t]
                      fun u => ContinuousMultilinearMap.mkPiRing ℝ (Fin m)
                        (iteratedDeriv m (fun v => chiMoment F S χ v) u) := by
                    filter_upwards [hopen.mem_nhds ht] with u hu
                    rw [iteratedFDerivWithin_of_isOpen hopen hu,
                      iteratedFDeriv_eq_mkPiRing_iteratedDeriv]
                  exact ((ContinuousMultilinearMap.mkPiRingCLM ℝ (Fin m) ℝ).hasFDerivAt.comp t
                    hd.hasFDerivAt).differentiableAt.congr_of_eventuallyEq heq
                    |>.differentiableWithinAt
                · have hklt : k < m := by omega
                  exact ((((ih ht_pos).1).differentiableAt_iteratedFDeriv
                    (Nat.cast_lt.2 hklt)).congr_of_eventuallyEq (by
                      filter_upwards [hopen.mem_nhds ht] with u hu
                      exact iteratedFDerivWithin_of_isOpen hopen hu)).differentiableWithinAt
            exact (hcd_on.contDiffAt (hopen.mem_nhds ⟨by linarith, by linarith⟩)).deriv_of_le
              (by norm_num)
        exact ⟨hcd_succ, hderiv_eq⟩
  have hcd_div : ContDiffOn ℝ N (fun κ => chiMoment F S χ κ / κ) (Ioi 0) := by
    intro κ hκ
    have h1 := (hstep N hκ).1
    exact (h1.div contDiffAt_id hκ.ne').contDiffWithinAt
  refine ⟨hcd_div, ?_⟩
  have hsub : Icc (κ_min / 4) (4 * κ_max) ⊆ Ioi 0 := fun κ hκ =>
    lt_of_lt_of_le (by positivity) hκ.1
  have hbd_each : ∀ m ≤ N, ∃ C > 0, ∀ κ ∈ Icc (κ_min / 4) (4 * κ_max),
      |iteratedDeriv m (fun k => chiMoment F S χ k / k) κ| ≤ C := fun m hm => by
    have hcont : ContinuousOn (iteratedDeriv m (fun k => chiMoment F S χ k / k))
        (Icc (κ_min / 4) (4 * κ_max)) := fun κ hκ =>
      ((hcd_div.contDiffAt (isOpen_Ioi.mem_nhds (hsub hκ))).continuousAt_iteratedDeriv
        (Nat.cast_le.2 hm)).continuousWithinAt
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact ⟨|C| + 1, by positivity, fun κ hκ => by
      have := hC κ hκ; rw [Real.norm_eq_abs] at this
      exact this.trans (by linarith [le_abs_self C])⟩
  choose Cf hCf_pos hCf using fun m : Fin (N + 1) => hbd_each m.1 (Nat.le_of_lt_succ m.2)
  refine ⟨∑ m : Fin (N + 1), Cf m,
    Finset.sum_pos (fun m _ => hCf_pos m) Finset.univ_nonempty,
    fun m hm κ hκ => (hCf ⟨m, Nat.lt_succ_of_le hm⟩ κ hκ).trans
      (Finset.single_le_sum (fun j _ => (hCf_pos j).le) (Finset.mem_univ _))⟩

private lemma chiMoment_div_deriv_bound {F κ_min κ_max : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) :
    ContDiffOn ℝ 5 (fun κ => chiMoment F (chiScaleRadius F) (chiScale F) κ / κ) (Ioi 0) ∧
    ∃ Cχ > 0, ∀ m ≤ 5, ∀ κ ∈ Icc (κ_min / 4) (4 * κ_max),
      |iteratedDeriv m (fun k => chiMoment F (chiScaleRadius F) (chiScale F) k / k) κ| ≤ Cχ :=
  chiMoment_div_deriv_bound_N 5 hF hκmin hκle

/-- Uniform `C^5_κ C^2_r` separable Gaussian bound on `cylKernelH` over `κ ∈ [κ_min / 4, 4 κ_max]`. -/
private lemma cylKernelH_deriv_bound {F κ_min κ_max ε : ℝ} (hF : 1 ≤ F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hε : 0 < ε) :
    ∃ M > 0, ∀ (i j : Fin 6) (m : ℕ), m ≤ 5 → ∀ (κ : ℝ), κ ∈ Icc (κ_min / 4) (4 * κ_max) →
      ∀ (c θ : ℝ),
        ContDiffAt ℝ 5 (fun k => cylKernelH F ε i j k c θ 0) κ ∧
        ContDiff ℝ 2 (fun r => iteratedDeriv m (fun k => cylKernelH F ε i j k c θ r) κ) ∧
        ∀ ℓ ≤ 2, ∀ (r : ℝ),
          |iteratedDeriv ℓ (fun r' => iteratedDeriv m (fun k => cylKernelH F ε i j k c θ r') κ) r| ≤
            M * rexp (-(F / (16 * κ_max)) * c ^ 2) * rexp (-(F * κ_min / 16) * r ^ 2) := by
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  set a := F / (16 * κ_max)
  set b := F * κ_min / 16
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  obtain ⟨hcd_χ, Cχ, hCχ, hbd_χ⟩ := chiMoment_div_deriv_bound hF0 hκmin hκle
  -- Bound on all derivatives `iteratedDeriv n (psiCut ε ^ 2)` up to order 7 (compact support!)
  have hψ_smooth : ContDiff ℝ ⊤ (fun t : ℝ => psiCut ε t ^ 2) := (contDiff_psiCut hε).pow 2
  have hψ_bd : ∃ Bψ > 0, ∀ n ≤ 7, ∀ t : ℝ, |iteratedDeriv n (fun u => psiCut ε u ^ 2) t| ≤ Bψ := by
    have hbd_n : ∀ n : Fin 8, ∃ B > 0, ∀ t : ℝ,
        |iteratedDeriv n.1 (fun u => psiCut ε u ^ 2) t| ≤ B := fun n => by
      have hc : Continuous (iteratedDeriv n.1 (fun u => psiCut ε u ^ 2)) :=
        hψ_smooth.continuous_iteratedDeriv n.1 le_top
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := -ε) (b := ε)).exists_bound_of_continuousOn
        hc.continuousOn
      refine ⟨|C| + 1, by positivity, fun t => ?_⟩
      by_cases ht : t ∈ Icc (-ε) ε
      · have := hC t ht; rw [Real.norm_eq_abs] at this
        exact this.trans (by linarith [le_abs_self C])
      · have hev : (fun u => psiCut ε u ^ 2) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          have habs : ε / 2 < |t| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at ht
            rcases ht with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds habs] with u hu
          have h0 : psiCut ε u = 0 := psiCut_eq_zero hε hu.le
          simp [h0]
        rw [hev.iteratedDeriv_eq, iteratedDeriv_const_zero]; simp; positivity
    choose Bf hBf_pos hBf using hbd_n
    exact ⟨∑ n : Fin 8, Bf n, Finset.sum_pos (fun n _ => hBf_pos n) Finset.univ_nonempty,
      fun n hn t => (hBf ⟨n, Nat.lt_succ_of_le hn⟩ t).trans
        (Finset.single_le_sum (fun j _ => (hBf_pos j).le) (Finset.mem_univ _))⟩
  obtain ⟨Bψ, hBψ, hψ_le⟩ := hψ_bd
  -- Uniform bound on all derivatives of `v ↦ kernelTensorVec v (cos θ) (sin θ) i`
  have hkt_smooth : ∀ (θ : ℝ) (k : Fin 6),
      ContDiff ℝ ⊤ (fun v : ℝ => kernelTensorVec v (Real.cos θ) (Real.sin θ) k) := by
    intro θ k; fin_cases k <;> (unfold kernelTensorVec; dsimp only; fun_prop)
  have hkt_bd : ∀ (n : ℕ) (θ v : ℝ) (k : Fin 6),
      |iteratedDeriv n (fun u => kernelTensorVec u (Real.cos θ) (Real.sin θ) k) v| ≤
        4 * (1 + |v|) ^ 2 := by
    intro n θ v k
    have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hs : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have hs2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    match n with
    | 0 =>
        simp only [iteratedDeriv_zero]
        exact (abs_kernelTensorVec_le v θ k).trans (by nlinarith [sq_nonneg (1 + |v|)])
    | 1 =>
        simp only [iteratedDeriv_one]
        fin_cases k <;> unfold kernelTensorVec <;> dsimp only
        · have : deriv (fun u : ℝ => u ^ 2) v = 2 * v := by simpa using (hasDerivAt_pow 2 v).deriv
          rw [this, abs_mul, abs_of_pos two_pos]; nlinarith [abs_nonneg v]
        · rw [deriv_const]; simp; positivity
        · rw [deriv_const]; simp; positivity
        · have : deriv (fun u : ℝ => Real.sqrt 2 * (u * Real.cos θ)) v =
              Real.sqrt 2 * Real.cos θ := by
            simpa using (((hasDerivAt_id v).mul_const (Real.cos θ)).const_mul (Real.sqrt 2)).deriv
          rw [this, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
          have : Real.sqrt 2 * |Real.cos θ| ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
          nlinarith [abs_nonneg v]
        · have : deriv (fun u : ℝ => Real.sqrt 2 * (u * Real.sin θ)) v =
              Real.sqrt 2 * Real.sin θ := by
            simpa using (((hasDerivAt_id v).mul_const (Real.sin θ)).const_mul (Real.sqrt 2)).deriv
          rw [this, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
          have : Real.sqrt 2 * |Real.sin θ| ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
          nlinarith [abs_nonneg v]
        · rw [deriv_const]; simp; positivity
    | 2 =>
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        fin_cases k <;> unfold kernelTensorVec <;> dsimp only
        · have h1 : deriv (fun u : ℝ => u ^ 2) = fun u => 2 * u := by
            ext u; simpa using (hasDerivAt_pow 2 u).deriv
          have h2 : deriv (fun u : ℝ => 2 * u) v = 2 := by
            simpa using ((hasDerivAt_id v).const_mul 2).deriv
          rw [h1, h2, abs_of_pos two_pos]; nlinarith [abs_nonneg v]
        · simp [deriv_const]; positivity
        · simp [deriv_const]; positivity
        · have h1 : deriv (fun u : ℝ => Real.sqrt 2 * (u * Real.cos θ)) =
              fun _ => Real.sqrt 2 * Real.cos θ := by
            ext u; simpa using (((hasDerivAt_id u).mul_const (Real.cos θ)).const_mul (Real.sqrt 2)).deriv
          rw [h1, deriv_const]; simp; positivity
        · have h1 : deriv (fun u : ℝ => Real.sqrt 2 * (u * Real.sin θ)) =
              fun _ => Real.sqrt 2 * Real.sin θ := by
            ext u; simpa using (((hasDerivAt_id u).mul_const (Real.sin θ)).const_mul (Real.sqrt 2)).deriv
          rw [h1, deriv_const]; simp; positivity
        · simp [deriv_const]; positivity
    | n + 3 =>
        have h2 : ∀ k' : Fin 6, ∃ C0 : ℝ,
            iteratedDeriv 2 (fun u : ℝ => kernelTensorVec u (Real.cos θ) (Real.sin θ) k') =
              fun _ => C0 := by
          intro k'; fin_cases k' <;> unfold kernelTensorVec <;> dsimp only
          · refine ⟨2, by ext u; rw [iteratedDeriv_succ, iteratedDeriv_one];
              have h1 : deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t := by
                ext t; simpa using (hasDerivAt_pow 2 t).deriv
              rw [h1]; simpa using ((hasDerivAt_id u).const_mul 2).deriv⟩
          · exact ⟨0, by ext u; simp [iteratedDeriv_succ, iteratedDeriv_one, deriv_const]⟩
          · exact ⟨0, by ext u; simp [iteratedDeriv_succ, iteratedDeriv_one, deriv_const]⟩
          · refine ⟨0, by ext u; rw [iteratedDeriv_succ, iteratedDeriv_one];
              have h1 : deriv (fun t : ℝ => Real.sqrt 2 * (t * Real.cos θ)) =
                  fun _ => Real.sqrt 2 * Real.cos θ := by
                ext t; simpa using (((hasDerivAt_id t).mul_const (Real.cos θ)).const_mul (Real.sqrt 2)).deriv
              rw [h1, deriv_const]⟩
          · refine ⟨0, by ext u; rw [iteratedDeriv_succ, iteratedDeriv_one];
              have h1 : deriv (fun t : ℝ => Real.sqrt 2 * (t * Real.sin θ)) =
                  fun _ => Real.sqrt 2 * Real.sin θ := by
                ext t; simpa using (((hasDerivAt_id t).mul_const (Real.sin θ)).const_mul (Real.sqrt 2)).deriv
              rw [h1, deriv_const]⟩
          · exact ⟨0, by ext u; simp [iteratedDeriv_succ, iteratedDeriv_one, deriv_const]⟩
        obtain ⟨C0, hC0⟩ := h2 k
        have hzero : iteratedDeriv (n + 3) (fun u => kernelTensorVec u (Real.cos θ) (Real.sin θ) k) v = 0 := by
          have : n + 3 = (n + 1) + 2 := by omega
          rw [this, iteratedDeriv_add_right, hC0]
          exact iteratedDeriv_const (Nat.succ_ne_zero n) C0
        rw [hzero, abs_zero]; positivity
  -- Bound on `H_c(κ, c) = (chiMoment ... κ / κ) * rexp (-(F/2) * c^2 * κ⁻¹)` up to `m ≤ 5`
  have hHc_bd : ∃ M_c > 0, ∀ m ≤ 5, ∀ κ ∈ Icc (κ_min / 4) (4 * κ_max), ∀ c : ℝ,
      |iteratedDeriv m (fun k =>
          (chiMoment F (chiScaleRadius F) (chiScale F) k / k) *
            rexp (-(F / 2) * c ^ 2 * k⁻¹)) κ| ≤ M_c * rexp (-a * c ^ 2) := by
    choose Cinv hCinv_pos hCinv using fun p : Fin 6 => iteratedDeriv_inv_pow_exp p.1 0
    set CinvMax := ∑ p : Fin 6, Cinv p
    have hCinvMax : 0 < CinvMax :=
      Finset.sum_pos (fun p _ => hCinv_pos p) Finset.univ_nonempty
    set Kinv := (1 + (κ_min / 4)⁻¹) ^ 10
    set Pc := (2 + a⁻¹) ^ 10 * ((Nat.factorial 10 : ℕ) : ℝ) * rexp 1
    set M_c := 32 * Cχ * CinvMax * Kinv * (1 + F / 2) ^ 5 * Pc
    refine ⟨M_c, by positivity, fun m hm κ hκ c => ?_⟩
    have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ.1
    have hcd1 : ContDiffAt ℝ m (fun k => chiMoment F (chiScaleRadius F) (chiScale F) k / k) κ :=
      (hcd_χ.contDiffAt (isOpen_Ioi.mem_nhds hκ0)).of_le (Nat.cast_le.2 hm)
    have hcd2 : ContDiffAt ℝ m (fun k => rexp (-(F / 2) * c ^ 2 * k⁻¹)) κ :=
      (Real.contDiff_exp.contDiffAt.comp κ
        (contDiffAt_const.mul (contDiffAt_id.inv hκ0.ne'))).of_le le_top
    rw [iteratedDeriv_mul hcd1 hcd2]
    have hterm : ∀ p ∈ Finset.range (m + 1),
        |(m.choose p : ℝ) *
          iteratedDeriv p (fun k => chiMoment F (chiScaleRadius F) (chiScale F) k / k) κ *
          iteratedDeriv (m - p) (fun k => rexp (-(F / 2) * c ^ 2 * k⁻¹)) κ| ≤
        (m.choose p : ℝ) * (Cχ * CinvMax * Kinv * (1 + F / 2) ^ 5 * Pc * rexp (-a * c ^ 2)) := by
      intro p hp
      have hpm : p ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
      have hq : m - p ≤ 5 := by omega
      have h1 := hbd_χ p (hpm.trans hm) κ hκ
      have h2 := (hCinv ⟨m - p, Nat.lt_succ_of_le hq⟩ (by positivity : 0 < κ_min / 4)
        (by linarith) (-(F / 2) * c ^ 2) hκ).2
      simp only [pow_zero, one_mul, zero_add] at h2
      have hCi : Cinv ⟨m - p, Nat.lt_succ_of_le hq⟩ ≤ CinvMax :=
        Finset.single_le_sum (fun j _ => (hCinv_pos j).le) (Finset.mem_univ _)
      have hKi : (1 + (κ_min / 4)⁻¹) ^ (2 * (m - p)) ≤ Kinv :=
        pow_le_pow_right₀ (by linarith [inv_pos.2 (by positivity : 0 < κ_min / 4)]) (by omega)
      have hβ : (1 + |-(F / 2) * c ^ 2|) ^ (m - p) ≤ (1 + F / 2) ^ 5 * (1 + |c|) ^ 10 := by
        have hβ1 : 1 + |-(F / 2) * c ^ 2| ≤ (1 + F / 2) * (1 + |c|) ^ 2 := by
          rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_nonneg (sq_nonneg c), ← sq_abs c]
          nlinarith [abs_nonneg c, sq_nonneg |c|]
        calc (1 + |-(F / 2) * c ^ 2|) ^ (m - p)
            ≤ ((1 + F / 2) * (1 + |c|) ^ 2) ^ (m - p) := pow_le_pow_left₀ (by positivity) hβ1 _
          _ = (1 + F / 2) ^ (m - p) * ((1 + |c|) ^ 2) ^ (m - p) := mul_pow _ _ _
          _ ≤ (1 + F / 2) ^ 5 * (1 + |c|) ^ 10 := by
              rw [← pow_mul]
              exact mul_le_mul (pow_le_pow_right₀ (by linarith) hq)
                (pow_le_pow_right₀ (by linarith [abs_nonneg c]) (by omega))
                (by positivity) (by positivity)
      have hexp : rexp (-(F / 2) * c ^ 2 * κ⁻¹) ≤ rexp (-a * c ^ 2) * rexp (-a * c ^ 2) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
        have hdiv : 1 / (8 * κ_max) ≤ 1 / (2 * κ) :=
          one_div_le_one_div_of_le (by positivity) (by linarith [hκ.2])
        have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ F * c ^ 2)
        dsimp only [a]; field_simp [hκ0.ne', hκmax.ne'] at hmul ⊢; nlinarith [sq_nonneg c]
      have hpc := one_add_abs_pow_mul_exp_neg_sq_le 10 ha c
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc (m.choose p : ℝ) *
            |iteratedDeriv p (fun k => chiMoment F (chiScaleRadius F) (chiScale F) k / k) κ| *
            |iteratedDeriv (m - p) (fun k => rexp (-(F / 2) * c ^ 2 * k⁻¹)) κ|
          ≤ (m.choose p : ℝ) * Cχ *
              (CinvMax * Kinv * ((1 + F / 2) ^ 5 * (1 + |c|) ^ 10) *
                (rexp (-a * c ^ 2) * rexp (-a * c ^ 2))) := by
            gcongr
            exact h2.trans (by gcongr)
        _ = (m.choose p : ℝ) * (Cχ * CinvMax * Kinv * (1 + F / 2) ^ 5 *
              ((1 + |c|) ^ 10 * rexp (-a * c ^ 2)) * rexp (-a * c ^ 2)) := by ring
        _ ≤ (m.choose p : ℝ) * (Cχ * CinvMax * Kinv * (1 + F / 2) ^ 5 * Pc * rexp (-a * c ^ 2)) := by
            gcongr
    have hsum : (∑ p ∈ Finset.range (m + 1), (m.choose p : ℝ)) ≤ 32 := by
      have : (∑ p ∈ Finset.range (m + 1), (m.choose p : ℝ)) = (2 : ℝ) ^ m := by
        exact_mod_cast Nat.sum_range_choose m
      rw [this]
      calc (2 : ℝ) ^ m ≤ (2 : ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) hm
        _ = 32 := by norm_num
    calc |∑ p ∈ Finset.range (m + 1), _|
        ≤ ∑ p ∈ Finset.range (m + 1), |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Finset.range (m + 1),
            (m.choose p : ℝ) * (Cχ * CinvMax * Kinv * (1 + F / 2) ^ 5 * Pc * rexp (-a * c ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = (∑ p ∈ Finset.range (m + 1), (m.choose p : ℝ)) *
            (Cχ * CinvMax * Kinv * (1 + F / 2) ^ 5 * Pc * rexp (-a * c ^ 2)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ M_c * rexp (-a * c ^ 2) := by
          dsimp only [M_c]
          have : 0 ≤ Cχ * CinvMax * Kinv * (1 + F / 2) ^ 5 * Pc * rexp (-a * c ^ 2) := by
            positivity
          nlinarith
  obtain ⟨M_c, hMc_pos, hHc_le⟩ := hHc_bd
  -- Bound on `∂_r^ℓ (r ^ N * rexp (-(F / 2) * κ * r ^ 2))` for `ℓ ≤ 2`, `N ≤ 10`, `κ ≤ 4 κ_max`
  have hgauss_r : ∀ (N ℓ : ℕ), N ≤ 10 → ℓ ≤ 2 → ∀ κ ∈ Icc (κ_min / 4) (4 * κ_max), ∀ r : ℝ,
      |iteratedDeriv ℓ (fun u : ℝ => u ^ N * rexp (-(F / 2) * κ * u ^ 2)) r| ≤
        (100 * (1 + F * (4 * κ_max)) ^ 2) * (1 + |r|) ^ (N + 2) * rexp (-2 * b * r ^ 2) := by
    intro N ℓ hN hℓ κ hκ r
    have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ.1
    have hexp_le : rexp (-(F / 2) * κ * r ^ 2) ≤ rexp (-2 * b * r ^ 2) := by
      refine Real.exp_le_exp.2 ?_; dsimp only [b]; nlinarith [hκ.1, sq_nonneg r]
    set λ0 := F * κ
    have hλ0 : 0 ≤ λ0 := by positivity
    have hλle : λ0 ≤ F * (4 * κ_max) := by dsimp only [λ0]; gcongr; exact hκ.2
    have hd1 : ∀ (q : ℕ) (u : ℝ),
        HasDerivAt (fun t : ℝ => t ^ q * rexp (-(F / 2) * κ * t ^ 2))
          (((q : ℝ) * u ^ (q - 1) - λ0 * u ^ (q + 1)) * rexp (-(F / 2) * κ * u ^ 2)) u := by
      intro q u
      have hp : HasDerivAt (fun t : ℝ => t ^ q) ((q : ℝ) * u ^ (q - 1)) u := hasDerivAt_pow q u
      have he : HasDerivAt (fun t : ℝ => rexp (-(F / 2) * κ * t ^ 2))
          (rexp (-(F / 2) * κ * u ^ 2) * (-λ0 * u)) u := by
        have hq : HasDerivAt (fun t : ℝ => -(F / 2) * κ * t ^ 2) (-λ0 * u) u := by
          have := ((hasDerivAt_pow 2 u).const_mul (-(F / 2) * κ))
          refine this.congr_deriv ?_; dsimp only [λ0]; ring
        exact hq.exp
      refine (hp.mul he).congr_deriv ?_
      cases q with
      | zero => simp [pow_succ]; ring
      | succ q' => simp only [pow_succ]; ring
    have hpow_le : ∀ {k : ℕ}, k ≤ N + 2 → |r| ^ k ≤ (1 + |r|) ^ (N + 2) := fun {k} hk =>
      (pow_le_pow_left₀ (abs_nonneg r) (by linarith : |r| ≤ 1 + |r|) k).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg r]) hk)
    match ℓ with
    | 0 =>
        simp only [iteratedDeriv_zero, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
        have h1 : |r| ^ N ≤ (1 + |r|) ^ (N + 2) := hpow_le (by omega)
        have h2 : (1 : ℝ) ≤ 100 * (1 + F * (4 * κ_max)) ^ 2 := by
          nlinarith [sq_nonneg (1 + F * (4 * κ_max)), show (0 : ℝ) ≤ F * (4 * κ_max) by positivity]
        calc |r| ^ N * rexp (-(F / 2) * κ * r ^ 2)
            ≤ 1 * (1 + |r|) ^ (N + 2) * rexp (-2 * b * r ^ 2) := by rw [one_mul]; gcongr
          _ ≤ (100 * (1 + F * (4 * κ_max)) ^ 2) * (1 + |r|) ^ (N + 2) * rexp (-2 * b * r ^ 2) := by
              gcongr
    | 1 =>
        rw [iteratedDeriv_one, (hd1 N r).deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
        have htri : |(N : ℝ) * r ^ (N - 1) - λ0 * r ^ (N + 1)| ≤
            ((N : ℝ) + λ0) * (1 + |r|) ^ (N + 2) := by
          calc _ ≤ |(N : ℝ) * r ^ (N - 1)| + |λ0 * r ^ (N + 1)| := abs_sub _ _
            _ = (N : ℝ) * |r| ^ (N - 1) + λ0 * |r| ^ (N + 1) := by
                rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg N), abs_of_nonneg hλ0,
                  abs_pow, abs_pow]
            _ ≤ (N : ℝ) * (1 + |r|) ^ (N + 2) + λ0 * (1 + |r|) ^ (N + 2) :=
                add_le_add (mul_le_mul_of_nonneg_left (hpow_le (by omega)) (Nat.cast_nonneg N))
                  (mul_le_mul_of_nonneg_left (hpow_le (by omega)) hλ0)
            _ = _ := by ring
        have hNle : (N : ℝ) + λ0 ≤ 100 * (1 + F * (4 * κ_max)) ^ 2 := by
          have hN10 : (N : ℝ) ≤ 10 := by exact_mod_cast hN
          nlinarith [sq_nonneg (F * (4 * κ_max)), show (0 : ℝ) ≤ F * (4 * κ_max) by positivity]
        calc _ ≤ ((N : ℝ) + λ0) * (1 + |r|) ^ (N + 2) * rexp (-2 * b * r ^ 2) := by gcongr
          _ ≤ _ := by gcongr
    | 2 =>
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hfun : deriv (fun t : ℝ => t ^ N * rexp (-(F / 2) * κ * t ^ 2)) =
            fun u => (N : ℝ) * (u ^ (N - 1) * rexp (-(F / 2) * κ * u ^ 2)) -
              λ0 * (u ^ (N + 1) * rexp (-(F / 2) * κ * u ^ 2)) := by
          ext u; rw [(hd1 N u).deriv]; ring
        rw [hfun]
        have hd2 := ((hd1 (N - 1) r).const_mul (N : ℝ)).sub ((hd1 (N + 1) r).const_mul λ0)
        rw [hd2.deriv]
        have hcoef : (N : ℝ) * ((N - 1 : ℕ) : ℝ) + (N : ℝ) * λ0 + λ0 * ((N + 1 : ℕ) : ℝ) +
            λ0 ^ 2 ≤ 100 * (1 + F * (4 * κ_max)) ^ 2 := by
          have hN10 : (N : ℝ) ≤ 10 := by exact_mod_cast hN
          have hNm : ((N - 1 : ℕ) : ℝ) ≤ 10 := by exact_mod_cast (Nat.sub_le N 1).trans hN
          have hNp : ((N + 1 : ℕ) : ℝ) ≤ 11 := by exact_mod_cast Nat.add_le_add_right hN 1
          nlinarith [sq_nonneg (F * (4 * κ_max)), show (0 : ℝ) ≤ F * (4 * κ_max) by positivity]
        have htri : |(N : ℝ) * ((((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1) - λ0 * r ^ (N - 1 + 1)) *
                rexp (-(F / 2) * κ * r ^ 2)) -
              λ0 * ((((N + 1 : ℕ) : ℝ) * r ^ (N + 1 - 1) - λ0 * r ^ (N + 1 + 1)) *
                rexp (-(F / 2) * κ * r ^ 2))| ≤
            ((N : ℝ) * ((N - 1 : ℕ) : ℝ) + (N : ℝ) * λ0 + λ0 * ((N + 1 : ℕ) : ℝ) + λ0 ^ 2) *
              (1 + |r|) ^ (N + 2) * rexp (-2 * b * r ^ 2) := by
          have hfact : (N : ℝ) * ((((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1) - λ0 * r ^ (N - 1 + 1)) *
                rexp (-(F / 2) * κ * r ^ 2)) -
              λ0 * ((((N + 1 : ℕ) : ℝ) * r ^ (N + 1 - 1) - λ0 * r ^ (N + 1 + 1)) *
                rexp (-(F / 2) * κ * r ^ 2)) =
              (((N : ℝ) * ((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1) -
                  (N : ℝ) * λ0 * r ^ (N - 1 + 1)) -
                (λ0 * ((N + 1 : ℕ) : ℝ) * r ^ (N + 1 - 1) -
                  λ0 ^ 2 * r ^ (N + 1 + 1))) * rexp (-(F / 2) * κ * r ^ 2) := by ring
          rw [hfact, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hpoly : |((N : ℝ) * ((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1) -
                (N : ℝ) * λ0 * r ^ (N - 1 + 1)) -
              (λ0 * ((N + 1 : ℕ) : ℝ) * r ^ (N + 1 - 1) - λ0 ^ 2 * r ^ (N + 1 + 1))| ≤
              ((N : ℝ) * ((N - 1 : ℕ) : ℝ) + (N : ℝ) * λ0 + λ0 * ((N + 1 : ℕ) : ℝ) + λ0 ^ 2) *
                (1 + |r|) ^ (N + 2) := by
            have t1 : |(N : ℝ) * ((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1)| ≤
                (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (1 + |r|) ^ (N + 2) := by
              rw [abs_mul, abs_of_nonneg (by positivity), abs_pow]
              exact mul_le_mul_of_nonneg_left (hpow_le (by omega)) (by positivity)
            have t2 : |(N : ℝ) * λ0 * r ^ (N - 1 + 1)| ≤
                (N : ℝ) * λ0 * (1 + |r|) ^ (N + 2) := by
              rw [abs_mul, abs_of_nonneg (by positivity), abs_pow]
              exact mul_le_mul_of_nonneg_left (hpow_le (by omega)) (by positivity)
            have t3 : |λ0 * ((N + 1 : ℕ) : ℝ) * r ^ (N + 1 - 1)| ≤
                λ0 * ((N + 1 : ℕ) : ℝ) * (1 + |r|) ^ (N + 2) := by
              rw [abs_mul, abs_of_nonneg (by positivity), abs_pow]
              exact mul_le_mul_of_nonneg_left (hpow_le (by omega)) (by positivity)
            have t4 : |λ0 ^ 2 * r ^ (N + 1 + 1)| ≤ λ0 ^ 2 * (1 + |r|) ^ (N + 2) := by
              rw [abs_mul, abs_of_nonneg (by positivity), abs_pow]
              exact mul_le_mul_of_nonneg_left (hpow_le (by omega)) (by positivity)
            calc _ ≤ |(N : ℝ) * ((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1) -
                      (N : ℝ) * λ0 * r ^ (N - 1 + 1)| +
                    |λ0 * ((N + 1 : ℕ) : ℝ) * r ^ (N + 1 - 1) - λ0 ^ 2 * r ^ (N + 1 + 1)| :=
                  abs_sub _ _
              _ ≤ (|(N : ℝ) * ((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1)| +
                    |(N : ℝ) * λ0 * r ^ (N - 1 + 1)|) +
                  (|λ0 * ((N + 1 : ℕ) : ℝ) * r ^ (N + 1 - 1)| +
                    |λ0 ^ 2 * r ^ (N + 1 + 1)|) := add_le_add (abs_sub _ _) (abs_sub _ _)
              _ ≤ _ := by linarith
          calc _ ≤ _ * rexp (-(F / 2) * κ * r ^ 2) := by gcongr
            _ ≤ _ := by gcongr
        exact htri.trans (by gcongr)
  -- Now assemble the total uniform constant `M` via Leibniz rule in `κ` (`m ≤ 5`) and `r` (`ℓ ≤ 2`)!
  set C_g := 100 * (1 + F * (4 * κ_max)) ^ 2
  set C_r := 4 * (1 + 4 * κ_max) ^ 4 * Bψ * (1 + F / 2) ^ 5 * C_g * (1 + 4 * κ_max) ^ 2
  set Pc4 := (2 + (a / 2)⁻¹) ^ 4 * ((Nat.factorial 4 : ℕ) : ℝ) * rexp 1
  set Pr16 := (2 + b⁻¹) ^ 16 * ((Nat.factorial 16 : ℕ) : ℝ) * rexp 1
  set M_tot := 32 * M_c * (32 * 32 * 16 * 16 * C_r) * Pc4 * Pr16
  -- Note: `M_c` already gave `rexp (-a c²)`, wait: `kernelTensorVec` adds `(1 + |c|)^4`!
  -- So absorb `(1 + |c|)^4` using `a_eff = a / 2`? NO — `hHc_le` above used `rexp (-a c²)` with
  -- `a = F / (16 κ_max)`, whereas the exponent was `-F c² / (2 κ) ≤ -4 * (F / (32 κ_max)) c²`!
  -- Wait: `-F / (2 κ) ≤ -F / (8 κ_max) = -2 a`! Above `hHc_le` split `-2a = -a - a` to absorb `(1+|c|)^10`,
  -- so if we absorb `(1 + |c|)^14` inside `hHc_le` (literally replacing `10` with `14`!), we keep
  -- the EXACT SAME `rexp (-a c²)` with ZERO loss in `a`!!
  -- Even cleaner: prove `hHc_le_14` directly (`(1 + |c|)^4 * |∂_κ^p H_c| ≤ M_c14 * rexp (-a c²)`)
  -- by using `Pc14` right here!
  have hHc_c4 : ∃ M_c4 > 0, ∀ p ≤ 5, ∀ κ ∈ Icc (κ_min / 4) (4 * κ_max), ∀ c : ℝ,
      (1 + |c|) ^ 4 * |iteratedDeriv p (fun k =>
          (chiMoment F (chiScaleRadius F) (chiScale F) k / k) *
            rexp (-(F / 2) * c ^ 2 * k⁻¹)) κ| ≤ M_c4 * rexp (-a * c ^ 2) := by
    -- Wait: `(1 + |c|)^4 * rexp (-a c²)` only loses `rexp (-a/2 c²)` unless we absorb `(1+|c|)^14`
    -- against the FIRST `-a c²` in `rexp (-2 a c²)`. Let's repeat the 15-line calc with `14`!
    choose Cinv hCinv_pos hCinv using fun p : Fin 6 => iteratedDeriv_inv_pow_exp p.1 0
    set CinvMax := ∑ p : Fin 6, Cinv p
    have hCinvMax : 0 < CinvMax :=
      Finset.sum_pos (fun p _ => hCinv_pos p) Finset.univ_nonempty
    set Kinv := (1 + (κ_min / 4)⁻¹) ^ 10
    set Pc14 := (2 + a⁻¹) ^ 14 * ((Nat.factorial 14 : ℕ) : ℝ) * rexp 1
    refine ⟨32 * Cχ * CinvMax * Kinv * (1 + F / 2) ^ 5 * Pc14, by positivity,
      fun m hm κ hκ c => ?_⟩
    have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ.1
    have hcd1 : ContDiffAt ℝ m (fun k => chiMoment F (chiScaleRadius F) (chiScale F) k / k) κ :=
      (hcd_χ.contDiffAt (isOpen_Ioi.mem_nhds hκ0)).of_le (Nat.cast_le.2 hm)
    have hcd2 : ContDiffAt ℝ m (fun k => rexp (-(F / 2) * c ^ 2 * k⁻¹)) κ :=
      (Real.contDiff_exp.contDiffAt.comp κ
        (contDiffAt_const.mul (contDiffAt_id.inv hκ0.ne'))).of_le le_top
    rw [iteratedDeriv_mul hcd1 hcd2]
    have hpc14 := one_add_abs_pow_mul_exp_neg_sq_le 14 ha c
    have hterm : ∀ p ∈ Finset.range (m + 1),
        (1 + |c|) ^ 4 * |(m.choose p : ℝ) *
          iteratedDeriv p (fun k => chiMoment F (chiScaleRadius F) (chiScale F) k / k) κ *
          iteratedDeriv (m - p) (fun k => rexp (-(F / 2) * c ^ 2 * k⁻¹)) κ| ≤
        (m.choose p : ℝ) * (Cχ * CinvMax * Kinv * (1 + F / 2) ^ 5 * Pc14 * rexp (-a * c ^ 2)) := by
      intro p hp
      have hpm : p ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
      have hq : m - p ≤ 5 := by omega
      have h1 := hbd_χ p (hpm.trans hm) κ hκ
      have h2 := (hCinv ⟨m - p, Nat.lt_succ_of_le hq⟩ (by positivity : 0 < κ_min / 4)
        (by linarith) (-(F / 2) * c ^ 2) hκ).2
      simp only [pow_zero, one_mul, zero_add] at h2
      have hCi : Cinv ⟨m - p, Nat.lt_succ_of_le hq⟩ ≤ CinvMax :=
        Finset.single_le_sum (fun j _ => (hCinv_pos j).le) (Finset.mem_univ _)
      have hKi : (1 + (κ_min / 4)⁻¹) ^ (2 * (m - p)) ≤ Kinv :=
        pow_le_pow_right₀ (by linarith [inv_pos.2 (by positivity : 0 < κ_min / 4)]) (by omega)
      have hβ : (1 + |-(F / 2) * c ^ 2|) ^ (m - p) ≤ (1 + F / 2) ^ 5 * (1 + |c|) ^ 10 := by
        have hβ1 : 1 + |-(F / 2) * c ^ 2| ≤ (1 + F / 2) * (1 + |c|) ^ 2 := by
          rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_nonneg (sq_nonneg c), ← sq_abs c]
          nlinarith [abs_nonneg c, sq_nonneg |c|]
        calc (1 + |-(F / 2) * c ^ 2|) ^ (m - p)
            ≤ ((1 + F / 2) * (1 + |c|) ^ 2) ^ (m - p) := pow_le_pow_left₀ (by positivity) hβ1 _
          _ = (1 + F / 2) ^ (m - p) * ((1 + |c|) ^ 2) ^ (m - p) := mul_pow _ _ _
          _ ≤ (1 + F / 2) ^ 5 * (1 + |c|) ^ 10 := by
              rw [← pow_mul]
              exact mul_le_mul (pow_le_pow_right₀ (by linarith) hq)
                (pow_le_pow_right₀ (by linarith [abs_nonneg c]) (by omega))
                (by positivity) (by positivity)
      have hexp : rexp (-(F / 2) * c ^ 2 * κ⁻¹) ≤ rexp (-a * c ^ 2) * rexp (-a * c ^ 2) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
        have hdiv : 1 / (8 * κ_max) ≤ 1 / (2 * κ) :=
          one_div_le_one_div_of_le (by positivity) (by linarith [hκ.2])
        have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ F * c ^ 2)
        dsimp only [a]; field_simp [hκ0.ne', hκmax.ne'] at hmul ⊢; nlinarith [sq_nonneg c]
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc (1 + |c|) ^ 4 * ((m.choose p : ℝ) *
            |iteratedDeriv p (fun k => chiMoment F (chiScaleRadius F) (chiScale F) k / k) κ| *
            |iteratedDeriv (m - p) (fun k => rexp (-(F / 2) * c ^ 2 * k⁻¹)) κ|)
          ≤ (1 + |c|) ^ 4 * ((m.choose p : ℝ) * Cχ *
              (CinvMax * Kinv * ((1 + F / 2) ^ 5 * (1 + |c|) ^ 10) *
                (rexp (-a * c ^ 2) * rexp (-a * c ^ 2)))) := by
            gcongr; exact h2.trans (by gcongr)
        _ = (m.choose p : ℝ) * (Cχ * CinvMax * Kinv * (1 + F / 2) ^ 5 *
              ((1 + |c|) ^ 14 * rexp (-a * c ^ 2)) * rexp (-a * c ^ 2)) := by ring
        _ ≤ (m.choose p : ℝ) * (Cχ * CinvMax * Kinv * (1 + F / 2) ^ 5 * Pc14 * rexp (-a * c ^ 2)) := by
            gcongr
    have hsum : (∑ p ∈ Finset.range (m + 1), (m.choose p : ℝ)) ≤ 32 := by
      have : (∑ p ∈ Finset.range (m + 1), (m.choose p : ℝ)) = (2 : ℝ) ^ m := by
        exact_mod_cast Nat.sum_range_choose m
      rw [this]; calc (2 : ℝ) ^ m ≤ (2 : ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) hm
        _ = 32 := by norm_num
    calc (1 + |c|) ^ 4 * |∑ p ∈ Finset.range (m + 1), _|
        ≤ (1 + |c|) ^ 4 * ∑ p ∈ Finset.range (m + 1), |_| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ Finset.range (m + 1), (1 + |c|) ^ 4 * |_| := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ Finset.range (m + 1),
            (m.choose p : ℝ) * (Cχ * CinvMax * Kinv * (1 + F / 2) ^ 5 * Pc14 * rexp (-a * c ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = (∑ p ∈ Finset.range (m + 1), (m.choose p : ℝ)) *
            (Cχ * CinvMax * Kinv * (1 + F / 2) ^ 5 * Pc14 * rexp (-a * c ^ 2)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by
          have : 0 ≤ Cχ * CinvMax * Kinv * (1 + F / 2) ^ 5 * Pc14 * rexp (-a * c ^ 2) := by
            positivity
          nlinarith
  obtain ⟨M_c4, hMc4_pos, hHc4⟩ := hHc_c4
  -- Assemble the `H_r` derivative bound and multiply with `hHc4`!
  set M_final := 32 * M_c4 * (32 * 32 * 16 * 16 * 64 * (1 + F / 2) ^ 5 * C_g *
    (1 + 4 * κ_max) ^ 6 * 16 * Bψ) * Pr16
  refine ⟨M_final, by positivity, fun i j m hm κ hκ c θ => ?_⟩
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ.1
  -- Smoothness of `k ↦ cylKernelH F ε i j k c θ r` at `κ`
  have hH_cd_k : ∀ r : ℝ, ContDiffAt ℝ 5 (fun k => cylKernelH F ε i j k c θ r) κ := fun r => by
    unfold cylKernelH
    have h1 : ContDiffAt ℝ 5 (fun k => chiMoment F (chiScaleRadius F) (chiScale F) k / k) κ :=
      hcd_χ.contDiffAt (isOpen_Ioi.mem_nhds hκ0)
    have h2 : ContDiffAt ℝ 5 (fun k => rexp (-F * (c ^ 2 / (2 * k) + k * r ^ 2 / 2))) κ :=
      (Real.contDiff_exp.contDiffAt.comp κ
        (contDiffAt_const.mul ((contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id)
          (mul_ne_zero two_ne_zero hκ0.ne')).add
          ((contDiffAt_id.mul contDiffAt_const).div_const 2)))).of_le le_top
    have h3 : ContDiffAt ℝ 5 (fun k => kernelTensorVec (c - k * r) (Real.cos θ) (Real.sin θ) i) κ :=
      ((hkt_smooth θ i).comp (contDiff_const.sub (contDiff_id.mul contDiff_const))).contDiffAt.of_le le_top
    have h4 : ContDiffAt ℝ 5 (fun k => kernelTensorVec (c + k * r) (Real.cos θ) (Real.sin θ) j) κ :=
      ((hkt_smooth θ j).comp (contDiff_const.add (contDiff_id.mul contDiff_const))).contDiffAt.of_le le_top
    have h5 : ContDiffAt ℝ 5 (fun k => psiCut ε (c - k * r) ^ 2) κ :=
      (hψ_smooth.comp (contDiff_const.sub (contDiff_id.mul contDiff_const))).contDiffAt.of_le le_top
    exact (((h1.mul h2).mul h3).mul h4).mul h5
  -- Factor `cylKernelH = H_c(k, c) * (E_r(k, r) * (G_-(c - k r) * G_+(c + k r)))`
  let Hc : ℝ → ℝ := fun k =>
    (chiMoment F (chiScaleRadius F) (chiScale F) k / k) * rexp (-(F / 2) * c ^ 2 * k⁻¹)
  let Er : ℝ → ℝ → ℝ := fun r k => rexp (-(F / 2) * r ^ 2 * k)
  let Gm : ℝ → ℝ := fun v => kernelTensorVec v (Real.cos θ) (Real.sin θ) i * psiCut ε v ^ 2
  let Gp : ℝ → ℝ := fun v => kernelTensorVec v (Real.cos θ) (Real.sin θ) j
  have hGm_smooth : ContDiff ℝ ⊤ Gm := (hkt_smooth θ i).mul hψ_smooth
  have hGp_smooth : ContDiff ℝ ⊤ Gp := hkt_smooth θ j
  have hGm_bd : ∀ n ≤ 7, ∀ v : ℝ, |iteratedDeriv n Gm v| ≤ 128 * 4 * Bψ * (1 + |v|) ^ 2 := by
    intro n hn v
    rw [iteratedDeriv_mul ((hkt_smooth θ i).contDiffAt.of_le le_top)
      (hψ_smooth.contDiffAt.of_le le_top)]
    have hsum : (∑ q ∈ Finset.range (n + 1), (n.choose q : ℝ)) ≤ 128 := by
      have : (∑ q ∈ Finset.range (n + 1), (n.choose q : ℝ)) = (2 : ℝ) ^ n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [this]; calc (2 : ℝ) ^ n ≤ (2 : ℝ) ^ 7 := pow_le_pow_right₀ (by norm_num) hn
        _ = 128 := by norm_num
    calc |∑ q ∈ Finset.range (n + 1), _| ≤ ∑ q ∈ Finset.range (n + 1), |_| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Finset.range (n + 1), (n.choose q : ℝ) * (4 * Bψ * (1 + |v|) ^ 2) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqn : q ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have h1 := hkt_bd q θ v i
          have h2 := hψ_le (n - q) (by omega) v
          calc (n.choose q : ℝ) * |iteratedDeriv q _ v| * |iteratedDeriv (n - q) _ v|
              ≤ (n.choose q : ℝ) * (4 * (1 + |v|) ^ 2) * Bψ := by gcongr
            _ = (n.choose q : ℝ) * (4 * Bψ * (1 + |v|) ^ 2) := by ring
      _ = (∑ q ∈ Finset.range (n + 1), (n.choose q : ℝ)) * (4 * Bψ * (1 + |v|) ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 128 * 4 * Bψ * (1 + |v|) ^ 2 := by
          have : 0 ≤ 4 * Bψ * (1 + |v|) ^ 2 := by positivity
          nlinarith
  have hfact_eq : ∀ r k : ℝ, k ≠ 0 →
      cylKernelH F ε i j k c θ r = Hc k * (Er r k * (Gm (c + (-r) * k) * Gp (c + r * k))) := by
    intro r k hk
    unfold cylKernelH; dsimp only [Hc, Er, Gm, Gp]
    have hexp : rexp (-F * (c ^ 2 / (2 * k) + k * r ^ 2 / 2)) =
        rexp (-(F / 2) * c ^ 2 * k⁻¹) * rexp (-(F / 2) * r ^ 2 * k) := by
      rw [← Real.exp_add]; congr 1; field_simp [hk]; ring
    rw [hexp]; ring_nf
  -- Explicit formula for `iteratedDeriv m (k ↦ cylKernelH ... k c θ r) κ` as a finite sum of
  -- smooth functions of `r`!
  have hiter_eq : ∀ r : ℝ,
      iteratedDeriv m (fun k => cylKernelH F ε i j k c θ r) κ =
      ∑ p ∈ Finset.range (m + 1), (m.choose p : ℝ) * iteratedDeriv p Hc κ *
        (∑ q ∈ Finset.range (m - p + 1), ((m - p).choose q : ℝ) *
          ((-(F / 2)) ^ q *
            (∑ s ∈ Finset.range (m - p - q + 1), ((m - p - q).choose s : ℝ) * (-1 : ℝ) ^ s *
              ((r ^ (2 * q + (m - p - q)) * rexp (-(F / 2) * κ * r ^ 2)) *
                (iteratedDeriv s Gm (c - κ * r) *
                  iteratedDeriv (m - p - q - s) Gp (c + κ * r)))))) := by
    intro r
    have hev : (fun k => cylKernelH F ε i j k c θ r) =ᶠ[𝓝 κ]
        fun k => Hc k * (Er r k * (Gm (c + (-r) * k) * Gp (c + r * k))) := by
      filter_upwards [isOpen_Ioi.mem_nhds hκ0] with k hk
      exact hfact_eq r k hk.ne'
    rw [hev.iteratedDeriv_eq]
    have hHc_cd : ContDiffAt ℝ m Hc κ :=
      ((hcd_χ.contDiffAt (isOpen_Ioi.mem_nhds hκ0)).mul
        ((Real.contDiff_exp.contDiffAt.comp κ
          (contDiffAt_const.mul (contDiffAt_id.inv hκ0.ne'))).of_le le_top)).of_le (Nat.cast_le.2 hm)
    have hEr_cd : ∀ n : ℕ, ContDiffAt ℝ n (Er r) κ := fun n =>
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt.of_le le_top
    have hGm_cd : ∀ n : ℕ, ContDiffAt ℝ n (fun k => Gm (c + (-r) * k)) κ := fun n =>
      (hGm_smooth.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffAt.of_le le_top
    have hGp_cd : ∀ n : ℕ, ContDiffAt ℝ n (fun k => Gp (c + r * k)) κ := fun n =>
      (hGp_smooth.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffAt.of_le le_top
    rw [iteratedDeriv_mul hHc_cd ((hEr_cd m).mul ((hGm_cd m).mul (hGp_cd m)))]
    refine Finset.sum_congr rfl fun p hp => ?_
    congr 1
    rw [iteratedDeriv_mul (hEr_cd (m - p)) ((hGm_cd (m - p)).mul (hGp_cd (m - p)))]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [iteratedDeriv_exp_neg_mul q ((F / 2) * r ^ 2) κ,
      iteratedDeriv_mul (hGm_cd (m - p - q)) (hGp_cd (m - p - q))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [iteratedDeriv_comp_affine s hGm_smooth c (-r) κ,
      iteratedDeriv_comp_affine (m - p - q - s) hGp_smooth c r κ]
    have hs_le : s ≤ m - p - q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    have hpow_r : (-r) ^ s * r ^ (m - p - q - s) = (-1 : ℝ) ^ s * r ^ (m - p - q) := by
      rw [show -r = (-1 : ℝ) * r by ring, mul_pow, mul_assoc, ← pow_add,
        Nat.add_sub_cancel' hs_le]
    have hpow_e : (-(F / 2 * r ^ 2)) ^ q = (-(F / 2)) ^ q * r ^ (2 * q) := by
      rw [show -(F / 2 * r ^ 2) = -(F / 2) * r ^ 2 by ring, mul_pow, ← pow_mul]
    have hsub_eq : c + (-r) * κ = c - κ * r := by ring
    have hadd_eq : c + r * κ = c + κ * r := by ring
    have hexp_eq : -((F / 2) * r ^ 2) * κ = -(F / 2) * κ * r ^ 2 := by ring
    rw [hsub_eq, hadd_eq, hexp_eq, hpow_e]
    calc ((m - p).choose q : ℝ) * ((-(F / 2)) ^ q * r ^ (2 * q) * rexp (-(F / 2) * κ * r ^ 2)) *
          (((m - p - q).choose s : ℝ) * ((-r) ^ s * iteratedDeriv s Gm (c - κ * r)) *
            (r ^ (m - p - q - s) * iteratedDeriv (m - p - q - s) Gp (c + κ * r)))
        = ((m - p).choose q : ℝ) * (-(F / 2)) ^ q * ((m - p - q).choose s : ℝ) *
            (((-r) ^ s * r ^ (m - p - q - s)) * r ^ (2 * q) * rexp (-(F / 2) * κ * r ^ 2)) *
            (iteratedDeriv s Gm (c - κ * r) * iteratedDeriv (m - p - q - s) Gp (c + κ * r)) := by
          ring
      _ = ((m - p).choose q : ℝ) * (( -(F / 2)) ^ q * (((m - p - q).choose s : ℝ) * (-1 : ℝ) ^ s *
            ((r ^ (2 * q + (m - p - q)) * rexp (-(F / 2) * κ * r ^ 2)) *
              (iteratedDeriv s Gm (c - κ * r) * iteratedDeriv (m - p - q - s) Gp (c + κ * r))))) := by
          rw [hpow_r, pow_add]; ring
  have hfun_eq : (fun r => iteratedDeriv m (fun k => cylKernelH F ε i j k c θ r) κ) =
      fun r => ∑ p ∈ Finset.range (m + 1), (m.choose p : ℝ) * iteratedDeriv p Hc κ *
        (∑ q ∈ Finset.range (m - p + 1), ((m - p).choose q : ℝ) *
          ((-(F / 2)) ^ q *
            (∑ s ∈ Finset.range (m - p - q + 1), ((m - p - q).choose s : ℝ) * (-1 : ℝ) ^ s *
              ((r ^ (2 * q + (m - p - q)) * rexp (-(F / 2) * κ * r ^ 2)) *
                (iteratedDeriv s Gm (c - κ * r) *
                  iteratedDeriv (m - p - q - s) Gp (c + κ * r)))))) := funext hiter_eq
  have hcd_r : ContDiff ℝ 2 (fun r => iteratedDeriv m (fun k => cylKernelH F ε i j k c θ r) κ) := by
    rw [hfun_eq]
    refine ContDiff.sum fun p _ => contDiff_const.mul (ContDiff.sum fun q _ =>
      contDiff_const.mul (contDiff_const.mul (ContDiff.sum fun s _ =>
        contDiff_const.mul (((contDiff_id.pow _).mul
          (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2)))).mul
          (((hGm_smooth.iteratedDeriv s).comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
            ((hGp_smooth.iteratedDeriv _).comp (contDiff_const.add (contDiff_const.mul contDiff_id))))))))
  refine ⟨hH_cd_k 0, hcd_r, fun ℓ hℓ r => ?_⟩
  -- Term-by-term bound on `iteratedDeriv ℓ` of the finite sum `hfun_eq`!
  rw [hfun_eq]
  have hterm_r : ∀ (N s t : ℕ), N ≤ 10 → s ≤ 5 → t ≤ 5 →
      |iteratedDeriv ℓ (fun u : ℝ =>
          (u ^ N * rexp (-(F / 2) * κ * u ^ 2)) *
            (iteratedDeriv s Gm (c - κ * u) * iteratedDeriv t Gp (c + κ * u))) r| ≤
        16 * C_g * (1 + 4 * κ_max) ^ 6 * (128 * 16 * Bψ) *
          (1 + |c|) ^ 4 * (1 + |r|) ^ 16 * rexp (-2 * b * r ^ 2) := by
    intro N s t hN hs ht
    have hcdA : ContDiff ℝ ⊤ (fun u : ℝ => u ^ N * rexp (-(F / 2) * κ * u ^ 2)) :=
      (contDiff_id.pow N).mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2)))
    have hcdB : ContDiff ℝ ⊤ (fun u : ℝ => iteratedDeriv s Gm (c + (-κ) * u)) :=
      (hGm_smooth.iteratedDeriv s).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    have hcdC : ContDiff ℝ ⊤ (fun u : ℝ => iteratedDeriv t Gp (c + κ * u)) :=
      (hGp_smooth.iteratedDeriv t).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    have hsub_eq : (fun u : ℝ => iteratedDeriv s Gm (c - κ * u)) =
        fun u => iteratedDeriv s Gm (c + (-κ) * u) := by ext u; ring_nf
    rw [hsub_eq, iteratedDeriv_mul (hcdA.contDiffAt.of_le le_top)
      ((hcdB.mul hcdC).contDiffAt.of_le le_top)]
    have hcr_m : 1 + |c + (-κ) * r| ≤ (1 + 4 * κ_max) * (1 + |c|) * (1 + |r|) := by
      have : |c + (-κ) * r| ≤ |c| + 4 * κ_max * |r| := by
        calc |c + (-κ) * r| ≤ |c| + |(-κ) * r| := abs_add_le _ _
          _ = |c| + κ * |r| := by rw [abs_mul, abs_neg, abs_of_pos hκ0]
          _ ≤ |c| + 4 * κ_max * |r| := by gcongr; exact hκ.2
      nlinarith [abs_nonneg c, abs_nonneg r, hκmax]
    have hcr_p : 1 + |c + κ * r| ≤ (1 + 4 * κ_max) * (1 + |c|) * (1 + |r|) := by
      have : |c + κ * r| ≤ |c| + 4 * κ_max * |r| := by
        calc |c + κ * r| ≤ |c| + |κ * r| := abs_add_le _ _
          _ = |c| + κ * |r| := by rw [abs_mul, abs_of_pos hκ0]
          _ ≤ |c| + 4 * κ_max * |r| := by gcongr; exact hκ.2
      nlinarith [abs_nonneg c, abs_nonneg r, hκmax]
    have hsum_ℓ : (∑ d ∈ Finset.range (ℓ + 1), (ℓ.choose d : ℝ)) ≤ 4 := by
      have : (∑ d ∈ Finset.range (ℓ + 1), (ℓ.choose d : ℝ)) = (2 : ℝ) ^ ℓ := by
        exact_mod_cast Nat.sum_range_choose ℓ
      rw [this]; calc (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hℓ
        _ = 4 := by norm_num
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Finset.range (ℓ + 1), |_|
        ≤ ∑ d ∈ Finset.range (ℓ + 1), (ℓ.choose d : ℝ) *
            (4 * C_g * (1 + 4 * κ_max) ^ 6 * (128 * 16 * Bψ) *
              (1 + |c|) ^ 4 * (1 + |r|) ^ 16 * rexp (-2 * b * r ^ 2)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hdℓ : d ≤ ℓ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
            iteratedDeriv_mul (hcdB.contDiffAt.of_le le_top) (hcdC.contDiffAt.of_le le_top)]
          have hA := hgauss_r N d hN (hdℓ.trans hℓ) κ hκ r
          have hBC : |∑ e ∈ Finset.range (ℓ - d + 1), _| ≤
              4 * ((1 + 4 * κ_max) ^ 6 * (128 * 16 * Bψ) * (1 + |c|) ^ 4 * (1 + |r|) ^ 4) := by
            have hse : (∑ e ∈ Finset.range (ℓ - d + 1), ((ℓ - d).choose e : ℝ)) ≤ 4 := by
              have : (∑ e ∈ Finset.range (ℓ - d + 1), ((ℓ - d).choose e : ℝ)) =
                  (2 : ℝ) ^ (ℓ - d) := by exact_mod_cast Nat.sum_range_choose (ℓ - d)
              rw [this]; calc (2 : ℝ) ^ (ℓ - d) ≤ (2 : ℝ) ^ 2 :=
                pow_le_pow_right₀ (by norm_num) (by omega)
                _ = 4 := by norm_num
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc _ ≤ ∑ e ∈ Finset.range (ℓ - d + 1), ((ℓ - d).choose e : ℝ) *
                  ((1 + 4 * κ_max) ^ 6 * (128 * 16 * Bψ) * (1 + |c|) ^ 4 * (1 + |r|) ^ 4) := by
                refine Finset.sum_le_sum fun e he => ?_
                have hed : e ≤ ℓ - d := Nat.lt_succ_iff.1 (Finset.mem_range.1 he)
                rw [iteratedDeriv_comp_affine e (hGm_smooth.iteratedDeriv s) c (-κ) r,
                  iteratedDeriv_comp_affine (ℓ - d - e) (hGp_smooth.iteratedDeriv t) c κ r,
                  ← iteratedDeriv_add_right, ← iteratedDeriv_add_right]
                rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg,
                  abs_of_pos hκ0, abs_of_nonneg (Nat.cast_nonneg _)]
                have hGm_e := hGm_bd (e + s) (by omega) (c + (-κ) * r)
                have hGp_e := hkt_bd (ℓ - d - e + t) θ (c + κ * r) j
                have hκpow : κ ^ e * κ ^ (ℓ - d - e) ≤ (1 + 4 * κ_max) ^ 2 := by
                  rw [← pow_add, Nat.add_sub_cancel' hed]
                  exact (pow_le_pow_left₀ hκ0.le (by linarith [hκ.2]) _).trans
                    (pow_le_pow_right₀ (by linarith) (by omega))
                calc ((ℓ - d).choose e : ℝ) * (κ ^ e * |iteratedDeriv (e + s) Gm (c + (-κ) * r)|) *
                      (κ ^ (ℓ - d - e) * |iteratedDeriv (ℓ - d - e + t) Gp (c + κ * r)|)
                    ≤ ((ℓ - d).choose e : ℝ) * (κ ^ e * (128 * 4 * Bψ * (1 + |c + (-κ) * r|) ^ 2)) *
                        (κ ^ (ℓ - d - e) * (4 * (1 + |c + κ * r|) ^ 2)) := by gcongr
                  _ = ((ℓ - d).choose e : ℝ) * ((κ ^ e * κ ^ (ℓ - d - e)) * (128 * 16 * Bψ) *
                        ((1 + |c + (-κ) * r|) ^ 2 * (1 + |c + κ * r|) ^ 2)) := by ring
                  _ ≤ ((ℓ - d).choose e : ℝ) * ((1 + 4 * κ_max) ^ 2 * (128 * 16 * Bψ) *
                        (((1 + 4 * κ_max) * (1 + |c|) * (1 + |r|)) ^ 2 *
                          ((1 + 4 * κ_max) * (1 + |c|) * (1 + |r|)) ^ 2)) := by gcongr
                  _ = ((ℓ - d).choose e : ℝ) *
                        ((1 + 4 * κ_max) ^ 6 * (128 * 16 * Bψ) * (1 + |c|) ^ 4 * (1 + |r|) ^ 4) := by
                      ring
              _ = _ := (Finset.sum_mul _ _ _).symm
              _ ≤ _ := by
                  have : 0 ≤ (1 + 4 * κ_max) ^ 6 * (128 * 16 * Bψ) * (1 + |c|) ^ 4 * (1 + |r|) ^ 4 := by
                    positivity
                  nlinarith
          have hpow16 : (1 + |r|) ^ (N + 2) * (1 + |r|) ^ 4 ≤ (1 + |r|) ^ 16 := by
            rw [← pow_add]; exact pow_le_pow_right₀ (by linarith [abs_nonneg r]) (by omega)
          calc (ℓ.choose d : ℝ) * |iteratedDeriv d _ r| * |∑ e ∈ Finset.range (ℓ - d + 1), _|
              ≤ (ℓ.choose d : ℝ) * (C_g * (1 + |r|) ^ (N + 2) * rexp (-2 * b * r ^ 2)) *
                  (4 * ((1 + 4 * κ_max) ^ 6 * (128 * 16 * Bψ) * (1 + |c|) ^ 4 * (1 + |r|) ^ 4)) := by
                gcongr
            _ = (ℓ.choose d : ℝ) * (4 * C_g * (1 + 4 * κ_max) ^ 6 * (128 * 16 * Bψ) *
                  (1 + |c|) ^ 4 * ((1 + |r|) ^ (N + 2) * (1 + |r|) ^ 4) * rexp (-2 * b * r ^ 2)) := by
                ring
            _ ≤ (ℓ.choose d : ℝ) * (4 * C_g * (1 + 4 * κ_max) ^ 6 * (128 * 16 * Bψ) *
                  (1 + |c|) ^ 4 * (1 + |r|) ^ 16 * rexp (-2 * b * r ^ 2)) := by gcongr
      _ = (∑ d ∈ Finset.range (ℓ + 1), (ℓ.choose d : ℝ)) *
            (4 * C_g * (1 + 4 * κ_max) ^ 6 * (128 * 16 * Bψ) *
              (1 + |c|) ^ 4 * (1 + |r|) ^ 16 * rexp (-2 * b * r ^ 2)) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by
          have : 0 ≤ 4 * C_g * (1 + 4 * κ_max) ^ 6 * (128 * 16 * Bψ) *
              (1 + |c|) ^ 4 * (1 + |r|) ^ 16 * rexp (-2 * b * r ^ 2) := by positivity
          nlinarith
  -- Push `iteratedDeriv ℓ` inside the three finite sums and apply `hHc4`, `hterm_r`, `Pr16`!
  have hpr16 := one_add_abs_pow_mul_exp_neg_sq_le 16 hb r
  have hhexp_r : rexp (-2 * b * r ^ 2) = rexp (-b * r ^ 2) * rexp (-b * r ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hlin_sum : ∀ {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ),
      (∀ x ∈ S, ContDiff ℝ 2 (g x)) →
      iteratedDeriv ℓ (fun u => ∑ x ∈ S, g x u) r = ∑ x ∈ S, iteratedDeriv ℓ (g x) r := by
    intro ι S g hg
    classical
    induction S using Finset.induction_on with
    | empty => simp [iteratedDeriv_const_zero]
    | insert a s ha ih =>
        have h1 : ContDiffAt ℝ ℓ (g a) r :=
          ((hg a (Finset.mem_insert_self a s)).contDiffAt).of_le (Nat.cast_le.2 hℓ)
        have h2 : ContDiffAt ℝ ℓ (fun u => ∑ x ∈ s, g x u) r :=
          (ContDiff.sum fun x hx => hg x (Finset.mem_insert_of_mem hx)).contDiffAt.of_le
            (Nat.cast_le.2 hℓ)
        have heq : (fun u => ∑ x ∈ insert a s, g x u) = fun u => g a u + ∑ x ∈ s, g x u := by
          ext u; exact Finset.sum_insert ha
        rw [heq, iteratedDeriv_add h1 h2, Finset.sum_insert ha,
          ih fun x hx => hg x (Finset.mem_insert_of_mem hx)]
  have hterm_cd : ∀ (p q s : ℕ), ContDiff ℝ 2 (fun u : ℝ =>
      (u ^ (2 * q + (m - p - q)) * rexp (-(F / 2) * κ * u ^ 2)) *
        (iteratedDeriv s Gm (c - κ * u) * iteratedDeriv (m - p - q - s) Gp (c + κ * u))) := by
    intro p q s
    exact ((contDiff_id.pow _).mul
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2)))).mul
      (((hGm_smooth.iteratedDeriv s).comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
        ((hGp_smooth.iteratedDeriv _).comp (contDiff_const.add (contDiff_const.mul contDiff_id))))
  rw [hlin_sum _ _ (fun p _ => contDiff_const.mul (ContDiff.sum fun q _ =>
    contDiff_const.mul (contDiff_const.mul (ContDiff.sum fun s _ =>
      contDiff_const.mul (hterm_cd p q s)))))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum_m : (∑ p ∈ Finset.range (m + 1), (m.choose p : ℝ)) ≤ 32 := by
    have : (∑ p ∈ Finset.range (m + 1), (m.choose p : ℝ)) = (2 : ℝ) ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    rw [this]; calc (2 : ℝ) ^ m ≤ (2 : ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) hm
      _ = 32 := by norm_num
  set Kinner := 32 * 32 * 16 * 16 * 64 * (1 + F / 2) ^ 5 * C_g * (1 + 4 * κ_max) ^ 6 * 16 * Bψ
  calc ∑ p ∈ Finset.range (m + 1), |_|
      ≤ ∑ p ∈ Finset.range (m + 1),
          (m.choose p : ℝ) * (M_c4 * Kinner * Pr16 * rexp (-a * c ^ 2) * rexp (-b * r ^ 2)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpm : p ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
        rw [iteratedDeriv_const_mul ((ContDiff.sum fun q _ => contDiff_const.mul
          (contDiff_const.mul (ContDiff.sum fun s _ => contDiff_const.mul (hterm_cd p q s)))).contDiffAt.of_le
          (Nat.cast_le.2 hℓ)),
          hlin_sum _ _ (fun q _ => contDiff_const.mul (contDiff_const.mul
            (ContDiff.sum fun s _ => contDiff_const.mul (hterm_cd p q s))))]
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hinner_q : |∑ q ∈ Finset.range (m - p + 1), _| ≤
            Kinner * (1 + |c|) ^ 4 * (1 + |r|) ^ 16 * rexp (-2 * b * r ^ 2) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hsq : (∑ q ∈ Finset.range (m - p + 1), ((m - p).choose q : ℝ)) ≤ 32 := by
            have : (∑ q ∈ Finset.range (m - p + 1), ((m - p).choose q : ℝ)) = (2 : ℝ) ^ (m - p) := by
              exact_mod_cast Nat.sum_range_choose (m - p)
            rw [this]; calc (2 : ℝ) ^ (m - p) ≤ (2 : ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) (by omega)
              _ = 32 := by norm_num
          calc ∑ q ∈ Finset.range (m - p + 1), |_|
              ≤ ∑ q ∈ Finset.range (m - p + 1), ((m - p).choose q : ℝ) *
                  ((1 + F / 2) ^ 5 * 32 * (16 * C_g * (1 + 4 * κ_max) ^ 6 * (128 * 16 * Bψ) *
                    (1 + |c|) ^ 4 * (1 + |r|) ^ 16 * rexp (-2 * b * r ^ 2))) := by
                refine Finset.sum_le_sum fun q hq => ?_
                have hqmp : q ≤ m - p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
                rw [iteratedDeriv_const_mul ((contDiff_const.mul (ContDiff.sum fun s _ =>
                  contDiff_const.mul (hterm_cd p q s))).contDiffAt.of_le (Nat.cast_le.2 hℓ)),
                  iteratedDeriv_const_mul ((ContDiff.sum fun s _ =>
                    contDiff_const.mul (hterm_cd p q s)).contDiffAt.of_le (Nat.cast_le.2 hℓ)),
                  hlin_sum _ _ (fun s _ => contDiff_const.mul (hterm_cd p q s))]
                rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg,
                  abs_of_pos (by positivity)]
                have hFpow : (F / 2) ^ q ≤ (1 + F / 2) ^ 5 :=
                  (pow_le_pow_left₀ (by positivity) (by linarith) q).trans
                    (pow_le_pow_right₀ (by linarith) (by omega))
                have hss : |∑ s ∈ Finset.range (m - p - q + 1), _| ≤
                    32 * (16 * C_g * (1 + 4 * κ_max) ^ 6 * (128 * 16 * Bψ) *
                      (1 + |c|) ^ 4 * (1 + |r|) ^ 16 * rexp (-2 * b * r ^ 2)) := by
                  have hsum_s : (∑ s ∈ Finset.range (m - p - q + 1), ((m - p - q).choose s : ℝ)) ≤ 32 := by
                    have : (∑ s ∈ Finset.range (m - p - q + 1), ((m - p - q).choose s : ℝ)) =
                        (2 : ℝ) ^ (m - p - q) := by exact_mod_cast Nat.sum_range_choose (m - p - q)
                    rw [this]; calc (2 : ℝ) ^ (m - p - q) ≤ (2 : ℝ) ^ 5 :=
                      pow_le_pow_right₀ (by norm_num) (by omega)
                      _ = 32 := by norm_num
                  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                  calc _ ≤ ∑ s ∈ Finset.range (m - p - q + 1), ((m - p - q).choose s : ℝ) *
                        (16 * C_g * (1 + 4 * κ_max) ^ 6 * (128 * 16 * Bψ) *
                          (1 + |c|) ^ 4 * (1 + |r|) ^ 16 * rexp (-2 * b * r ^ 2)) := by
                      refine Finset.sum_le_sum fun s hs => ?_
                      have hsmpq : s ≤ m - p - q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
                      rw [iteratedDeriv_const_mul ((hterm_cd p q s).contDiffAt.of_le (Nat.cast_le.2 hℓ)),
                        abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg,
                        abs_one, one_pow, mul_one]
                      exact mul_le_mul_of_nonneg_left
                        (hterm_r (2 * q + (m - p - q)) s (m - p - q - s) (by omega) (by omega) (by omega))
                        (Nat.cast_nonneg _)
                    _ = _ := (Finset.sum_mul _ _ _).symm
                    _ ≤ _ := by
                        have : 0 ≤ 16 * C_g * (1 + 4 * κ_max) ^ 6 * (128 * 16 * Bψ) *
                            (1 + |c|) ^ 4 * (1 + |r|) ^ 16 * rexp (-2 * b * r ^ 2) := by positivity
                        nlinarith
                calc ((m - p).choose q : ℝ) * ((F / 2) ^ q * |∑ s ∈ Finset.range (m - p - q + 1), _|)
                    ≤ ((m - p).choose q : ℝ) * ((1 + F / 2) ^ 5 *
                        (32 * (16 * C_g * (1 + 4 * κ_max) ^ 6 * (128 * 16 * Bψ) *
                          (1 + |c|) ^ 4 * (1 + |r|) ^ 16 * rexp (-2 * b * r ^ 2)))) := by gcongr
                  _ = _ := by ring
            _ = _ := (Finset.sum_mul _ _ _).symm
            _ ≤ Kinner * (1 + |c|) ^ 4 * (1 + |r|) ^ 16 * rexp (-2 * b * r ^ 2) := by
                dsimp only [Kinner]
                have hpos : 0 ≤ (1 + F / 2) ^ 5 * C_g * (1 + 4 * κ_max) ^ 6 * Bψ *
                    (1 + |c|) ^ 4 * (1 + |r|) ^ 16 * rexp (-2 * b * r ^ 2) := by positivity
                nlinarith
        have hHc_p := hHc4 p (hpm.trans hm) κ hκ c
        calc (m.choose p : ℝ) * |iteratedDeriv p Hc κ| * |∑ q ∈ Finset.range (m - p + 1), _|
            ≤ (m.choose p : ℝ) * |iteratedDeriv p Hc κ| *
                (Kinner * (1 + |c|) ^ 4 * (1 + |r|) ^ 16 * rexp (-2 * b * r ^ 2)) := by gcongr
          _ = (m.choose p : ℝ) * ((1 + |c|) ^ 4 * |iteratedDeriv p Hc κ|) *
                Kinner * ((1 + |r|) ^ 16 * rexp (-b * r ^ 2)) * rexp (-b * r ^ 2) := by
              rw [hhexp_r]; ring
          _ ≤ (m.choose p : ℝ) * (M_c4 * rexp (-a * c ^ 2)) * Kinner * Pr16 * rexp (-b * r ^ 2) := by
              gcongr
          _ = (m.choose p : ℝ) * (M_c4 * Kinner * Pr16 * rexp (-a * c ^ 2) * rexp (-b * r ^ 2)) := by
              ring
    _ = (∑ p ∈ Finset.range (m + 1), (m.choose p : ℝ)) *
          (M_c4 * Kinner * Pr16 * rexp (-a * c ^ 2) * rexp (-b * r ^ 2)) := (Finset.sum_mul _ _ _).symm
    _ ≤ M_final * rexp (-a * c ^ 2) * rexp (-b * r ^ 2) := by
        dsimp only [M_final, Kinner]
        have : 0 ≤ M_c4 * (32 * 32 * 16 * 16 * 64 * (1 + F / 2) ^ 5 * C_g *
            (1 + 4 * κ_max) ^ 6 * 16 * Bψ) * Pr16 * rexp (-a * c ^ 2) * rexp (-b * r ^ 2) := by
          positivity
        nlinarith

/-- Bend linear functional `L_θ(a) = bendForm (a 0) (a 1) (a 2) (cos θ) (sin θ)`. -/
def bendLinCLM (θ : ℝ) : E3 →L[ℝ] ℝ :=
  (Real.cos θ ^ 2) • EuclideanSpace.proj (0 : Fin 3) +
  (Real.sin θ ^ 2) • EuclideanSpace.proj (1 : Fin 3) +
  (2 * Real.cos θ * Real.sin θ) • EuclideanSpace.proj (2 : Fin 3)

lemma bendLinCLM_apply (θ : ℝ) (a : E3) :
    bendLinCLM θ a = bendForm (a 0) (a 1) (a 2) (Real.cos θ) (Real.sin θ) := by
  simp only [bendLinCLM, bendForm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    EuclideanSpace.proj_apply, smul_eq_mul]; ring

lemma opNorm_bendLinCLM_le (θ : ℝ) : ‖bendLinCLM θ‖ ≤ 4 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun a => ?_
  rw [bendLinCLM_apply, bendForm]
  have h0 : |a 0| ≤ ‖a‖ := by simpa using EuclideanSpace.norm_proj_le (0 : Fin 3) a
  have h1 : |a 1| ≤ ‖a‖ := by simpa using EuclideanSpace.norm_proj_le (1 : Fin 3) a
  have h2 : |a 2| ≤ ‖a‖ := by simpa using EuclideanSpace.norm_proj_le (2 : Fin 3) a
  have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hs : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hcs : |2 * Real.cos θ * Real.sin θ| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos]
    have : |Real.cos θ| * |Real.sin θ| ≤ 1 := by
      calc |Real.cos θ| * |Real.sin θ| ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    linarith
  have hc2 : |Real.cos θ ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hc
  have hs2 : |Real.sin θ ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hs
  rw [Real.norm_eq_abs]
  calc |a 0 * Real.cos θ ^ 2 + 2 * a 2 * Real.cos θ * Real.sin θ + a 1 * Real.sin θ ^ 2|
      ≤ |a 0 * Real.cos θ ^ 2 + 2 * a 2 * Real.cos θ * Real.sin θ| + |a 1 * Real.sin θ ^ 2| :=
        abs_add_le _ _
    _ ≤ |a 0 * Real.cos θ ^ 2| + |a 2 * (2 * Real.cos θ * Real.sin θ)| + |a 1 * Real.sin θ ^ 2| := by
        have := abs_add_le (a 0 * Real.cos θ ^ 2) (2 * a 2 * Real.cos θ * Real.sin θ)
        rw [show 2 * a 2 * Real.cos θ * Real.sin θ = a 2 * (2 * Real.cos θ * Real.sin θ) by ring] at this
        linarith
    _ = |a 0| * |Real.cos θ ^ 2| + |a 2| * |2 * Real.cos θ * Real.sin θ| + |a 1| * |Real.sin θ ^ 2| := by
        rw [abs_mul, abs_mul, abs_mul]
    _ ≤ ‖a‖ * 1 + ‖a‖ * 2 + ‖a‖ * 1 := by gcongr
    _ = 4 * ‖a‖ := by ring

/-- Rank-1 basis unit `E_{i,j} : S6 →L[ℂ] S6` sending `v ↦ v j • e_i`. -/
def matUnitCLM (i j : Fin 6) : S6 →L[ℂ] S6 :=
  (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℂ) j)
    (EuclideanSpace.single i (1 : ℂ)))

lemma cutSymCLM_eq_sum_matUnit (F a₁ a₂ b ε : ℝ) (ν : E3) :
    cutSymCLM F a₁ a₂ b ε ν =
      ∑ i : Fin 6, ∑ j : Fin 6,
        scatCutMatSym F a₁ a₂ b (chiScaleRadius F) (chiScale F) (fun μ => psiCut ε μ ^ 2)
          (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) i j • matUnitCLM i j := by
  ext v k
  simp only [cutSymCLM, matUnitCLM, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj_apply, PiLp.sum_apply,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply]
  rw [Finset.sum_eq_single k]
  · simp [ScatteringTensorSymbol3D.scatCutOpSym, mul_comm, mul_left_comm]
  · intro i _ hik; simp [Ne.symm hik]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

lemma opNorm_matUnitCLM_le (i j : Fin 6) : ‖matUnitCLM i j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  simp only [matUnitCLM, ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj_apply,
    norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, one_mul]
  exact EuclideanSpace.norm_proj_le j v

/-- **Main Part 1 Export (`norm_iteratedFDeriv_cutSymCLM_le`)**:
smoothness `ContDiffAt ℝ 5` and uniform `O(1 / √(1 + ‖ν‖²))` decay of all bend derivatives up to
order 5 on the real open bend tube `U_bend = {α : ∀ θ, κ_min / 2 ≤ bendForm α θ ≤ 2 κ_max}`. -/
theorem norm_iteratedFDeriv_cutSymCLM_le {F κ_min κ_max ε : ℝ} (hF : 1 ≤ F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hε : 0 < ε) :
    ∃ C₅ > 0, ∀ (α : E3),
      (∀ θ, κ_min / 2 ≤ bendForm (α 0) (α 1) (α 2) (Real.cos θ) (Real.sin θ) ∧
        bendForm (α 0) (α 1) (α 2) (Real.cos θ) (Real.sin θ) ≤ 2 * κ_max) →
      ∀ (ν : E3),
        ContDiffAt ℝ 5 (fun a : E3 => cutSymCLM F (a 0) (a 1) (a 2) ε ν) α ∧
        ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (fun a : E3 => cutSymCLM F (a 0) (a 1) (a 2) ε ν) α‖ ≤
          C₅ / √(1 + ‖ν‖ ^ 2) := by
  have hF0 : 0 < F := lt_of_lt_of_le one_pos hF
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  set a := F / (16 * κ_max)
  set b := F * κ_min / 16
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  obtain ⟨M, hM, hcyl⟩ := cylKernelH_deriv_bound hF hκmin hκle hε
  obtain ⟨Crad, hCrad, hrad⟩ := cyl_radon_decay_le ha
  -- Inner `r`-integral `J i j ν c θ κ`: smooth on `Ioo (κ_min/4) (4 κ_max)` with `fourier_1d_ibp2_pos` decay
  let J : Fin 6 → Fin 6 → E3 → ℝ → ℝ → ℝ → ℂ := fun i j ν c θ κ =>
    ∫ r : ℝ, (cylKernelH F ε i j κ c θ r : ℂ) *
      Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) * Complex.I)
  have hJ_deriv : ∀ (i j : Fin 6) (ν : E3) (c θ : ℝ) (m : ℕ), m ≤ 5 →
      ContDiffOn ℝ m (J i j ν c θ) (Ioo (κ_min / 4) (4 * κ_max)) ∧
      ∀ κ ∈ Ioo (κ_min / 4) (4 * κ_max),
        iteratedDeriv m (J i j ν c θ) κ =
          ∫ r : ℝ, ((iteratedDeriv m (fun k => cylKernelH F ε i j k c θ r) κ : ℝ) : ℂ) *
            Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
              Complex.I) := by
    intro i j ν c θ m hm
    induction m with
    | zero =>
        refine ⟨contDiffOn_zero.2 (fun κ hκ => ?_), fun κ _ => by simp [J]⟩
        refine (MeasureTheory.continuousAt_of_dominated
          (bound := fun r => M * rexp (-a * c ^ 2) * rexp (-b * r ^ 2))
          (Filter.Eventually.of_forall fun k => by
            by_cases hk : k ∈ Ioo (κ_min / 4) (4 * κ_max)
            · exact (Complex.continuous_ofReal.comp
                (hcyl i j 0 (Nat.zero_le 5) k ⟨hk.1.le, hk.2.le⟩ c θ).2.1.continuous).mul
                (by fun_prop) |>.aestronglyMeasurable
            · exact (Complex.continuous_ofReal.comp (by
                unfold cylKernelH
                have hkt : ∀ idx : Fin 6, Continuous (fun v : ℝ =>
                    kernelTensorVec v (Real.cos θ) (Real.sin θ) idx) := by
                  intro idx; fin_cases idx <;> (unfold kernelTensorVec; dsimp only; fun_prop)
                exact (((continuous_const.mul (by fun_prop)).mul
                  ((hkt i).comp (by fun_prop))).mul ((hkt j).comp (by fun_prop))).mul
                  (((contDiff_psiCut hε).continuous.comp (by fun_prop)).pow 2))).mul
                (by fun_prop) |>.aestronglyMeasurable)
          (by filter_upwards [isOpen_Ioo.mem_nhds hκ] with k hk
              exact Filter.Eventually.of_forall fun r => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
                simpa using (hcyl i j 0 (Nat.zero_le 5) k ⟨hk.1.le, hk.2.le⟩ c θ).2.2 0
                  (Nat.zero_le 2) r)
          ((integrable_exp_neg_mul_sq hb).const_mul _)
          (Filter.Eventually.of_forall fun r => by
            have hcd := (hcyl i j 0 (Nat.zero_le 5) κ ⟨hκ.1.le, hκ.2.le⟩ c θ).1
            -- Continuity at `κ` of `k ↦ cylKernelH F ε i j k c θ r`
            have hκ0 : 0 < κ := lt_trans (by positivity) hκ.1
            have hc_k : ContinuousAt (fun k => cylKernelH F ε i j k c θ r) κ := by
              unfold cylKernelH
              have hχc : ContinuousAt (fun k => chiMoment F (chiScaleRadius F) (chiScale F) k / k) κ :=
                ((chiMoment_div_deriv_bound hF0 hκmin hκle).1.contDiffAt
                  (isOpen_Ioi.mem_nhds hκ0)).continuousAt
              have hkt : ∀ idx : Fin 6, Continuous (fun v : ℝ =>
                  kernelTensorVec v (Real.cos θ) (Real.sin θ) idx) := by
                intro idx; fin_cases idx <;> (unfold kernelTensorVec; dsimp only; fun_prop)
              exact (((hχc.mul (Real.continuous_exp.continuousAt.comp
                (continuousAt_const.mul ((continuousAt_const.div
                  (continuousAt_const.mul continuousAt_id) (mul_ne_zero two_ne_zero hκ0.ne')).add
                  ((continuousAt_id.mul continuousAt_const).div_const 2))))).mul
                (((hkt i).continuousAt.comp (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))))).mul
                (((hkt j).continuousAt.comp (continuousAt_const.add (continuousAt_id.mul continuousAt_const))))).mul
                ((((contDiff_psiCut hε).continuous.continuousAt.comp
                  (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))).pow 2))
            exact (Complex.continuous_ofReal.continuousAt.comp hc_k).mul continuousAt_const)).continuousWithinAt
    | succ m ih =>
        obtain ⟨hcd_m, heq_m⟩ := ih (Nat.le_of_succ_le hm)
        have hdiff_on : ∀ κ ∈ Ioo (κ_min / 4) (4 * κ_max),
            HasDerivAt (iteratedDeriv m (J i j ν c θ))
              (∫ r : ℝ, ((iteratedDeriv (m + 1) (fun k => cylKernelH F ε i j k c θ r) κ : ℝ) : ℂ) *
                Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
                  Complex.I)) κ := by
          intro κ hκ
          obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 isOpen_Ioo κ hκ
          have hev : iteratedDeriv m (J i j ν c θ) =ᶠ[𝓝 κ]
              fun k => ∫ r : ℝ, ((iteratedDeriv m (fun t => cylKernelH F ε i j t c θ r) k : ℝ) : ℂ) *
                Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
                  Complex.I) := by
            filter_upwards [isOpen_Ioo.mem_nhds hκ] with k hk; exact heq_m k hk
          refine (HasDerivAt.congr_of_eventuallyEq ?_ hev)
          have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
            (F := fun k r => ((iteratedDeriv m (fun t => cylKernelH F ε i j t c θ r) k : ℝ) : ℂ) *
              Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
                Complex.I))
            (F' := fun k r => ((iteratedDeriv (m + 1) (fun t => cylKernelH F ε i j t c θ r) k : ℝ) : ℂ) *
              Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
                Complex.I))
            (bound := fun r => M * rexp (-a * c ^ 2) * rexp (-b * r ^ 2))
            (Metric.ball_mem_nhds κ hδ)
            (by filter_upwards [Metric.ball_mem_nhds κ hδ] with k hk
                have hk' := hsub hk
                exact ((Complex.continuous_ofReal.comp
                  (hcyl i j m (Nat.le_of_succ_le hm) k ⟨hk'.1.le, hk'.2.le⟩ c θ).2.1.continuous).mul
                  (by fun_prop)).aestronglyMeasurable)
            (((integrable_exp_neg_mul_sq hb).const_mul _).mono'
              (((Complex.continuous_ofReal.comp
                (hcyl i j m (Nat.le_of_succ_le hm) κ ⟨hκ.1.le, hκ.2.le⟩ c θ).2.1.continuous).mul
                (by fun_prop)).aestronglyMeasurable)
              (Filter.Eventually.of_forall fun r => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
                simpa using (hcyl i j m (Nat.le_of_succ_le hm) κ ⟨hκ.1.le, hκ.2.le⟩ c θ).2.2 0
                  (Nat.zero_le 2) r))
            (((Complex.continuous_ofReal.comp
              (hcyl i j (m + 1) hm κ ⟨hκ.1.le, hκ.2.le⟩ c θ).2.1.continuous).mul
              (by fun_prop)).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun r k hk => by
              have hk' := hsub hk
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                Complex.norm_exp_ofReal_mul_I, mul_one]
              simpa using (hcyl i j (m + 1) hm k ⟨hk'.1.le, hk'.2.le⟩ c θ).2.2 0 (Nat.zero_le 2) r)
            ((integrable_exp_neg_mul_sq hb).const_mul _)
            (Filter.Eventually.of_forall fun r k hk => by
              have hk' := hsub hk
              have hk0 : 0 < k := lt_trans (by positivity) hk'.1
              have hcd_k : ContDiffAt ℝ 5 (fun t => cylKernelH F ε i j t c θ r) k := by
                unfold cylKernelH
                have h1 := (chiMoment_div_deriv_bound hF0 hκmin hκle).1.contDiffAt
                  (isOpen_Ioi.mem_nhds hk0)
                have hkt : ∀ idx : Fin 6, ContDiff ℝ ⊤ (fun v : ℝ =>
                    kernelTensorVec v (Real.cos θ) (Real.sin θ) idx) := by
                  intro idx; fin_cases idx <;> (unfold kernelTensorVec; dsimp only; fun_prop)
                have h2 : ContDiffAt ℝ 5 (fun t => rexp (-F * (c ^ 2 / (2 * t) + t * r ^ 2 / 2))) k :=
                  (Real.contDiff_exp.contDiffAt.comp k
                    (contDiffAt_const.mul ((contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id)
                      (mul_ne_zero two_ne_zero hk0.ne')).add
                      ((contDiffAt_id.mul contDiffAt_const).div_const 2)))).of_le le_top
                exact (((h1.mul h2).mul
                  (((hkt i).comp (contDiff_const.sub (contDiff_id.mul contDiff_const))).contDiffAt.of_le le_top)).mul
                  (((hkt j).comp (contDiff_const.add (contDiff_id.mul contDiff_const))).contDiffAt.of_le le_top)).mul
                  ((((contDiff_psiCut hε).pow 2).comp
                    (contDiff_const.sub (contDiff_id.mul contDiff_const))).contDiffAt.of_le le_top)
              have hd_r := (hcd_k.differentiableAt_iteratedDeriv (by exact_mod_cast Nat.lt_of_succ_le hm)).hasDerivAt
              rw [← iteratedDeriv_succ] at hd_r
              exact (hd_r.ofReal_comp).mul_const _)
          exact hd.2
        have heq_succ : ∀ κ ∈ Ioo (κ_min / 4) (4 * κ_max),
            iteratedDeriv (m + 1) (J i j ν c θ) κ =
              ∫ r : ℝ, ((iteratedDeriv (m + 1) (fun k => cylKernelH F ε i j k c θ r) κ : ℝ) : ℂ) *
                Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
                  Complex.I) := fun κ hκ => by
          rw [iteratedDeriv_succ]; exact (hdiff_on κ hκ).deriv
        have hcont_succ : ContinuousOn (iteratedDeriv (m + 1) (J i j ν c θ))
            (Ioo (κ_min / 4) (4 * κ_max)) := by
          intro κ hκ
          refine ContinuousWithinAt.congr ?_ (fun k hk => (heq_succ k hk).symm) (heq_succ κ hκ).symm
          refine (MeasureTheory.continuousAt_of_dominated
            (bound := fun r => M * rexp (-a * c ^ 2) * rexp (-b * r ^ 2))
            (by filter_upwards [isOpen_Ioo.mem_nhds hκ] with k hk
                exact ((Complex.continuous_ofReal.comp
                  (hcyl i j (m + 1) hm k ⟨hk.1.le, hk.2.le⟩ c θ).2.1.continuous).mul
                  (by fun_prop)).aestronglyMeasurable)
            (by filter_upwards [isOpen_Ioo.mem_nhds hκ] with k hk
                exact Filter.Eventually.of_forall fun r => by
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                    Complex.norm_exp_ofReal_mul_I, mul_one]
                  simpa using (hcyl i j (m + 1) hm k ⟨hk.1.le, hk.2.le⟩ c θ).2.2 0
                    (Nat.zero_le 2) r)
            ((integrable_exp_neg_mul_sq hb).const_mul _)
            (Filter.Eventually.of_forall fun r => by
              have hκ0 : 0 < κ := lt_trans (by positivity) hκ.1
              have hcd_k : ContDiffAt ℝ 5 (fun t => cylKernelH F ε i j t c θ r) κ := by
                unfold cylKernelH
                have h1 := (chiMoment_div_deriv_bound hF0 hκmin hκle).1.contDiffAt
                  (isOpen_Ioi.mem_nhds hκ0)
                have hkt : ∀ idx : Fin 6, ContDiff ℝ ⊤ (fun v : ℝ =>
                    kernelTensorVec v (Real.cos θ) (Real.sin θ) idx) := by
                  intro idx; fin_cases idx <;> (unfold kernelTensorVec; dsimp only; fun_prop)
                have h2 : ContDiffAt ℝ 5 (fun t => rexp (-F * (c ^ 2 / (2 * t) + t * r ^ 2 / 2))) κ :=
                  (Real.contDiff_exp.contDiffAt.comp κ
                    (contDiffAt_const.mul ((contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id)
                      (mul_ne_zero two_ne_zero hκ0.ne')).add
                      ((contDiffAt_id.mul contDiffAt_const).div_const 2)))).of_le le_top
                exact (((h1.mul h2).mul
                  (((hkt i).comp (contDiff_const.sub (contDiff_id.mul contDiff_const))).contDiffAt.of_le le_top)).mul
                  (((hkt j).comp (contDiff_const.add (contDiff_id.mul contDiff_const))).contDiffAt.of_le le_top)).mul
                  ((((contDiff_psiCut hε).pow 2).comp
                    (contDiff_const.sub (contDiff_id.mul contDiff_const))).contDiffAt.of_le le_top)
              exact (Complex.continuous_ofReal.continuousAt.comp
                (hcd_k.continuousAt_iteratedDeriv (Nat.cast_le.2 hm))).mul continuousAt_const)).continuousWithinAt
        have hcd_succ : ContDiffOn ℝ (m + 1) (J i j ν c θ) (Ioo (κ_min / 4) (4 * κ_max)) := by
          rw [contDiffOn_iff_continuousOn_differentiableOn_deriv isOpen_Ioo.uniqueDiffOn]
          refine ⟨fun k hk => ?_, fun k hk => ?_⟩
          · have hk' : k ≤ m + 1 := Nat.cast_le.1 hk
            by_cases hkm : k = m + 1
            · subst hkm
              intro κ hκ
              refine ((ContinuousMultilinearMap.mkPiRingCLM ℝ (Fin (m + 1)) ℂ).continuous.continuousAt.comp_continuousWithinAt
                (hcont_succ κ hκ)).congr_of_eventuallyEq
                (by filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hκ)] with t ht
                    rw [iteratedFDerivWithin_of_isOpen isOpen_Ioo ht,
                      iteratedFDeriv_eq_mkPiRing_iteratedDeriv]; rfl)
                (by rw [iteratedFDerivWithin_of_isOpen isOpen_Ioo hκ,
                      iteratedFDeriv_eq_mkPiRing_iteratedDeriv]; rfl)
            · exact hcd_m.continuousOn_iteratedFDerivWithin (Nat.cast_le.2 (by omega))
                isOpen_Ioo.uniqueDiffOn
          · have hkle : k ≤ m := Nat.lt_succ_iff.1 (Nat.cast_lt.1 hk)
            by_cases hkm : k = m
            · subst hkm
              intro κ hκ
              have hev : iteratedFDerivWithin ℝ m (J i j ν c θ) (Ioo (κ_min / 4) (4 * κ_max)) =ᶠ[𝓝 κ]
                  fun t => ContinuousMultilinearMap.mkPiRing ℝ (Fin m)
                    (iteratedDeriv m (J i j ν c θ) t) := by
                filter_upwards [isOpen_Ioo.mem_nhds hκ] with t ht
                rw [iteratedFDerivWithin_of_isOpen isOpen_Ioo ht,
                  iteratedFDeriv_eq_mkPiRing_iteratedDeriv]
              exact (((ContinuousMultilinearMap.mkPiRingCLM ℝ (Fin m) ℂ).hasFDerivAt.comp κ
                (hdiff_on κ hκ).hasFDerivAt).differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
            · exact hcd_m.differentiableOn_iteratedFDerivWithin (Nat.cast_lt.2 (by omega))
                isOpen_Ioo.uniqueDiffOn
        exact ⟨hcd_succ, heq_succ⟩
  -- Apply `fourier_1d_ibp2_pos` to `iteratedDeriv m (J i j ν c θ) κ`!
  have hJ_ibp : ∀ (i j : Fin 6) (ν : E3) (c θ : ℝ) (m : ℕ), m ≤ 5 →
      ∀ κ ∈ Ioo (κ_min / 4) (4 * κ_max),
        ‖iteratedDeriv m (J i j ν c θ) κ‖ ≤
          (2 * M * √(π / b)) * rexp (-a * c ^ 2) /
            (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2) := by
    intro i j ν c θ m hm κ hκ
    rw [(hJ_deriv i j ν c θ m hm).2 κ hκ]
    set f : ℝ → ℝ := fun r => iteratedDeriv m (fun k => cylKernelH F ε i j k c θ r) κ
    have hcd2 : ContDiff ℝ 2 f := (hcyl i j m hm κ ⟨hκ.1.le, hκ.2.le⟩ c θ).2.1
    have hbd_f : ∀ ℓ ≤ 2, ∀ r : ℝ, |iteratedDeriv ℓ f r| ≤ M * rexp (-a * c ^ 2) * rexp (-b * r ^ 2) :=
      (hcyl i j m hm κ ⟨hκ.1.le, hκ.2.le⟩ c θ).2.2
    have h0 : Integrable f := ((integrable_exp_neg_mul_sq hb).const_mul _).mono'
      hcd2.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => by simpa using hbd_f 0 (Nat.zero_le 2) r)
    have h1 : Integrable (deriv f) := ((integrable_exp_neg_mul_sq hb).const_mul _).mono'
      (hcd2.continuous_deriv one_ne_zero).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => by simpa [iteratedDeriv_one] using hbd_f 1 (by norm_num) r)
    have h2 : Integrable (deriv (deriv f)) := ((integrable_exp_neg_mul_sq hb).const_mul _).mono'
      (by have : deriv (deriv f) = iteratedDeriv 2 f := by ext r; rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [this]; exact hcd2.continuous_iteratedDeriv 2 le_rfl).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => by
        simpa [iteratedDeriv_succ, iteratedDeriv_one] using hbd_f 2 le_rfl r)
    have hibp := fourier_1d_ibp2_pos (fun r => (hcd2.differentiable one_ne_zero r).hasDerivAt)
      (fun r => ((contDiff_succ_iff_deriv.1 hcd2).2.2.differentiable one_ne_zero r).hasDerivAt)
      h0 h1 h2 (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)
    have hint_g : ∫ r : ℝ, M * rexp (-a * c ^ 2) * rexp (-b * r ^ 2) =
        M * √(π / b) * rexp (-a * c ^ 2) := by
      rw [integral_const_mul, integral_gaussian b]; ring
    have hi0 : ∫ r : ℝ, |f r| ≤ M * √(π / b) * rexp (-a * c ^ 2) := by
      rw [← hint_g]
      exact integral_mono h0.abs ((integrable_exp_neg_mul_sq hb).const_mul _) fun r => by
        simpa using hbd_f 0 (Nat.zero_le 2) r
    have hi2 : ∫ r : ℝ, |deriv (deriv f) r| ≤ M * √(π / b) * rexp (-a * c ^ 2) := by
      rw [← hint_g]
      exact integral_mono h2.abs ((integrable_exp_neg_mul_sq hb).const_mul _) fun r => by
        simpa [iteratedDeriv_succ, iteratedDeriv_one] using hbd_f 2 le_rfl r
    refine hibp.trans ?_
    gcongr; linarith
  -- Now differentiate the `(θ, c)` integral on `ball α (κ_min / 16)` 5 times in `a : E3`!
  set C_entry : ℝ := 4 ^ 5 * (M * √(π / b)) * Crad
  set C₅ : ℝ := 36 * C_entry
  refine ⟨C₅, by positivity, fun α hα ν => ?_⟩
  set rα : ℝ := κ_min / 16
  have hrα : 0 < rα := by positivity
  have hball_tube : ∀ a ∈ Metric.ball α rα, ∀ θ : ℝ,
      bendLinCLM θ a ∈ Ioo (κ_min / 4) (4 * κ_max) := by
    intro a ha_mem θ
    have hdiff : |bendLinCLM θ a - bendLinCLM θ α| < κ_min / 4 := by
      rw [← map_sub, ← Real.norm_eq_abs]
      calc ‖bendLinCLM θ (a - α)‖ ≤ ‖bendLinCLM θ‖ * ‖a - α‖ := (bendLinCLM θ).le_opNorm _
        _ ≤ 4 * ‖a - α‖ := by gcongr; exact opNorm_bendLinCLM_le θ
        _ < 4 * rα := by gcongr; exact Metric.mem_ball.1 ha_mem |> fun h => by rwa [dist_eq_norm] at h
        _ = κ_min / 4 := by dsimp only [rα]; ring
    rw [bendLinCLM_apply] at hdiff ⊢
    have hαθ := hα θ
    rw [abs_sub_lt_iff] at hdiff
    exact ⟨by linarith, by linarith⟩
  -- For each `(i, j)`, prove `ContDiffAt ℝ 5` and `‖iteratedFDeriv ℝ k _ α‖ ≤ C_entry / √(1 + ‖ν‖²)`
  have hentry : ∀ (i j : Fin 6),
      ContDiffAt ℝ 5 (fun a : E3 =>
        scatCutMatSym F (a 0) (a 1) (a 2) (chiScaleRadius F) (chiScale F)
          (fun μ => psiCut ε μ ^ 2) (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) i j) α ∧
      ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (fun a : E3 =>
        scatCutMatSym F (a 0) (a 1) (a 2) (chiScaleRadius F) (chiScale F)
          (fun μ => psiCut ε μ ^ 2) (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) i j) α‖ ≤
        C_entry / √(1 + ‖ν‖ ^ 2) := by
    intro i j
    set μθc : Measure (ℝ × ℝ) := (volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume
    let F_entry : E3 → ℂ := fun a =>
      (1 / 2 : ℂ) * ∫ p : ℝ × ℝ, J i j ν p.2 p.1 (bendLinCLM p.1 a) ∂μθc
    have hF_eq_ball : ∀ a ∈ Metric.ball α rα,
        scatCutMatSym F (a 0) (a 1) (a 2) (chiScaleRadius F) (chiScale F)
          (fun μ => psiCut ε μ ^ 2) (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) i j = F_entry a := by
      intro a ha_mem
      have hbend_a : ∀ θ, κ_min / 4 ≤ bendForm (a 0) (a 1) (a 2) (Real.cos θ) (Real.sin θ) ∧
          bendForm (a 0) (a 1) (a 2) (Real.cos θ) (Real.sin θ) ≤ 4 * κ_max := fun θ => by
        have h := hball_tube a ha_mem θ
        rw [bendLinCLM_apply] at h; exact ⟨h.1.le, h.2.le⟩
      rw [scatCutMatSym_eq_cyl_integral hF (by positivity : 0 < κ_min / 4) (by linarith) hε
        hbend_a i j ν]
      dsimp only [F_entry, μθc]
      congr 1
      rw [integral_prod]
      · refine setIntegral_congr_fun measurableSet_Ioc fun θ _ =>
          integral_congr_ae (Filter.Eventually.of_forall fun c => by simp [J, bendLinCLM_apply])
      · refine ((integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
          ((integrable_exp_neg_mul_sq ha).const_mul (2 * M * √(π / b)))).mono' ?_ ?_
        · -- `AEStronglyMeasurable` on `Ioc 0 (2π) × ℝ` by continuity of `(θ, c) ↦ J i j ν c θ (L_θ a)`
          have hcont_J : Continuous (fun p : ℝ × ℝ => J i j ν p.2 p.1 (bendLinCLM p.1 a)) := by
            refine MeasureTheory.continuous_of_dominated
              (bound := fun r => M * rexp (-b * r ^ 2))
              (Filter.Eventually.of_forall fun p =>
                ((Complex.continuous_ofReal.comp (hcyl i j 0 (Nat.zero_le 5) (bendLinCLM p.1 a)
                  ⟨(hball_tube a ha_mem p.1).1.le, (hball_tube a ha_mem p.1).2.le⟩ p.2 p.1).2.1.continuous).mul
                  (by fun_prop)).aestronglyMeasurable)
              (Filter.Eventually.of_forall fun p => Filter.Eventually.of_forall fun r => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
                have h := (hcyl i j 0 (Nat.zero_le 5) (bendLinCLM p.1 a)
                  ⟨(hball_tube a ha_mem p.1).1.le, (hball_tube a ha_mem p.1).2.le⟩ p.2 p.1).2.2 0
                  (Nat.zero_le 2) r
                have hexp1 : rexp (-a * p.2 ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg p.2])
                exact h.trans (by
                  calc M * rexp (-a * p.2 ^ 2) * rexp (-b * r ^ 2)
                      ≤ M * 1 * rexp (-b * r ^ 2) := by gcongr
                    _ = M * rexp (-b * r ^ 2) := by ring))
              ((integrable_exp_neg_mul_sq hb).const_mul M)
              (Filter.Eventually.of_forall fun r => by
                have hc := continuous_cylKernelH_all hε i j (by positivity : 0 < κ_min / 4)
                  (fun θ => (hbend_a θ).1)
                have hc2 : Continuous (fun p : ℝ × ℝ =>
                    cylKernelH F ε i j (bendLinCLM p.1 a) p.2 p.1 r) := by
                  simpa only [bendLinCLM_apply] using
                    hc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
                exact (Complex.continuous_ofReal.comp hc2).mul (by fun_prop))
          exact hcont_J.aestronglyMeasurable
        · exact Filter.Eventually.of_forall fun p => by
            have h := hJ_ibp i j ν p.2 p.1 0 (Nat.zero_le 5) (bendLinCLM p.1 a) (hball_tube a ha_mem p.1)
            simp only [iteratedDeriv_zero] at h
            have hden : (1 : ℝ) ≤ 1 + (2 * π * (p.2 * ν 0 + ν 1 * Real.cos p.1 + ν 2 * Real.sin p.1)) ^ 2 :=
              by nlinarith [sq_nonneg (2 * π * (p.2 * ν 0 + ν 1 * Real.cos p.1 + ν 2 * Real.sin p.1))]
            exact h.trans (by rw [one_mul]; exact div_le_self (by positivity) hden)
    -- Multilinear integrand `M_k(a, p) := (mkPiRing (iteratedDeriv k J (L_θ a))).compCLM L_θ`
    let Mk : ∀ k : ℕ, E3 → (ℝ × ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin k => E3) ℂ :=
      fun k a p =>
        (ContinuousMultilinearMap.mkPiRing ℝ (Fin k)
          (iteratedDeriv k (J i j ν p.2 p.1) (bendLinCLM p.1 a))).compContinuousLinearMap
          (fun _ => bendLinCLM p.1)
    have hMk_norm : ∀ (k : ℕ), k ≤ 5 → ∀ a ∈ Metric.ball α rα, ∀ p : ℝ × ℝ,
        ‖Mk k a p‖ ≤ 4 ^ k * (2 * M * √(π / b)) * rexp (-a * p.2 ^ 2) /
          (1 + (2 * π * (p.2 * ν 0 + ν 1 * Real.cos p.1 + ν 2 * Real.sin p.1)) ^ 2) := by
      intro k hk a ha_mem p
      have h1 : ‖Mk k a p‖ ≤ ‖iteratedDeriv k (J i j ν p.2 p.1) (bendLinCLM p.1 a)‖ * 4 ^ k := by
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        have hmk : ‖ContinuousMultilinearMap.mkPiRing ℝ (Fin k)
            (iteratedDeriv k (J i j ν p.2 p.1) (bendLinCLM p.1 a))‖ ≤
            ‖iteratedDeriv k (J i j ν p.2 p.1) (bendLinCLM p.1 a)‖ := by
          rw [ContinuousMultilinearMap.norm_mkPiRing]
        have hprod : ∏ _ : Fin k, ‖bendLinCLM p.1‖ ≤ 4 ^ k := by
          calc ∏ _ : Fin k, ‖bendLinCLM p.1‖ ≤ ∏ _ : Fin k, (4 : ℝ) :=
                Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => opNorm_bendLinCLM_le p.1)
            _ = 4 ^ k := by simp
        exact mul_le_mul hmk hprod (by positivity) (norm_nonneg _)
      have h2 := hJ_ibp i j ν p.2 p.1 k hk (bendLinCLM p.1 a) (hball_tube a ha_mem p.1)
      calc ‖Mk k a p‖ ≤ _ * 4 ^ k := h1
        _ ≤ ((2 * M * √(π / b)) * rexp (-a * p.2 ^ 2) /
              (1 + (2 * π * (p.2 * ν 0 + ν 1 * Real.cos p.1 + ν 2 * Real.sin p.1)) ^ 2)) * 4 ^ k := by
            gcongr
        _ = _ := by ring
    have hMk_aesm : ∀ (k : ℕ), k ≤ 5 → ∀ a ∈ Metric.ball α rα,
        AEStronglyMeasurable (Mk k a) μθc := by
      intro k hk a ha_mem
      -- Continuity of `p ↦ Mk k a p` from `ℝ × ℝ` via `continuous_of_dominated` for `iteratedDeriv k J`!
      have hJ_cont_p : Continuous (fun p : ℝ × ℝ =>
          iteratedDeriv k (J i j ν p.2 p.1) (bendLinCLM p.1 a)) := by
        have heq : (fun p : ℝ × ℝ => iteratedDeriv k (J i j ν p.2 p.1) (bendLinCLM p.1 a)) =
            fun p => ∫ r : ℝ, ((iteratedDeriv k (fun t => cylKernelH F ε i j t p.2 p.1 r)
                (bendLinCLM p.1 a) : ℝ) : ℂ) *
              Complex.exp ((2 * π * r * (p.2 * ν 0 + ν 1 * Real.cos p.1 + ν 2 * Real.sin p.1) : ℝ) *
                Complex.I) := funext fun p =>
          (hJ_deriv i j ν p.2 p.1 k hk).2 (bendLinCLM p.1 a) (hball_tube a ha_mem p.1)
        rw [heq]
        refine MeasureTheory.continuous_of_dominated
          (bound := fun r => M * rexp (-b * r ^ 2))
          (Filter.Eventually.of_forall fun p =>
            ((Complex.continuous_ofReal.comp (hcyl i j k hk (bendLinCLM p.1 a)
              ⟨(hball_tube a ha_mem p.1).1.le, (hball_tube a ha_mem p.1).2.le⟩ p.2 p.1).2.1.continuous).mul
              (by fun_prop)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun p => Filter.Eventually.of_forall fun r => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            have h := (hcyl i j k hk (bendLinCLM p.1 a)
              ⟨(hball_tube a ha_mem p.1).1.le, (hball_tube a ha_mem p.1).2.le⟩ p.2 p.1).2.2 0
              (Nat.zero_le 2) r
            have hexp1 : rexp (-a * p.2 ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg p.2])
            exact h.trans (by calc M * rexp (-a * p.2 ^ 2) * rexp (-b * r ^ 2)
                ≤ M * 1 * rexp (-b * r ^ 2) := by gcongr
              _ = M * rexp (-b * r ^ 2) := by ring))
          ((integrable_exp_neg_mul_sq hb).const_mul M)
          (Filter.Eventually.of_forall fun r => by
            -- Joint continuity in `(θ, c)` of `iteratedDeriv k (t ↦ cylKernelH ... t c θ r) (L_θ a)`
            have hcd_all : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ => cylKernelH F ε i j q.1 q.2.1 q.2.2 r)
                (Ioi 0 ×ˢ univ) := by
              unfold cylKernelH
              have h1 : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ =>
                  chiMoment F (chiScaleRadius F) (chiScale F) q.1 / q.1) (Ioi 0 ×ˢ univ) :=
                (chiMoment_div_deriv_bound hF0 hκmin hκle).1.comp contDiffOn_fst (fun q hq => hq.1)
              have h2 : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ =>
                  rexp (-F * (q.2.1 ^ 2 / (2 * q.1) + q.1 * r ^ 2 / 2))) (Ioi 0 ×ˢ univ) :=
                Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul
                  (((contDiffOn_fst.comp contDiffOn_snd |>.pow 2).div (contDiffOn_const.mul contDiffOn_fst)
                    fun q hq => mul_ne_zero two_ne_zero hq.1.ne').add
                    ((contDiffOn_fst.mul contDiffOn_const).div_const 2)))
              have hkt : ∀ idx : Fin 6, ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ =>
                  kernelTensorVec q.1 (Real.cos q.2.2) (Real.sin q.2.2) idx) := by
                intro idx; fin_cases idx <;> (unfold kernelTensorVec; dsimp only; fun_prop)
              have h3 : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ =>
                  kernelTensorVec (q.2.1 - q.1 * r) (Real.cos q.2.2) (Real.sin q.2.2) i)
                  (Ioi 0 ×ˢ univ) :=
                ((hkt i).comp (by fun_prop : ContDiff ℝ ⊤ fun q : ℝ × ℝ × ℝ =>
                  (q.2.1 - q.1 * r, q.2.1, q.2.2))).contDiffOn.of_le le_top
              have h4 : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ =>
                  kernelTensorVec (q.2.1 + q.1 * r) (Real.cos q.2.2) (Real.sin q.2.2) j)
                  (Ioi 0 ×ˢ univ) :=
                ((hkt j).comp (by fun_prop : ContDiff ℝ ⊤ fun q : ℝ × ℝ × ℝ =>
                  (q.2.1 + q.1 * r, q.2.1, q.2.2))).contDiffOn.of_le le_top
              have h5 : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ => psiCut ε (q.2.1 - q.1 * r) ^ 2)
                  (Ioi 0 ×ˢ univ) :=
                (((contDiff_psiCut hε).pow 2).comp (by fun_prop : ContDiff ℝ ⊤ fun q : ℝ × ℝ × ℝ =>
                  q.2.1 - q.1 * r)).contDiffOn.of_le le_top
              exact (((h1.mul h2).mul h3).mul h4).mul h5
            have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := isOpen_Ioi.prod isOpen_univ
            have hcont_iter := (hcd_all.continuousOn_iteratedFDerivWithin (m := k) (Nat.cast_le.2 hk)
              hopen.uniqueDiffOn).clm_apply continuousOn_const
            have hmap_cont : Continuous (fun p : ℝ × ℝ => (bendLinCLM p.1 a, p.2, p.1)) := by
              have hL : Continuous (fun θ : ℝ => bendLinCLM θ a) := by
                simp only [bendLinCLM_apply]; unfold bendForm; fun_prop
              exact (hL.comp continuous_fst).prodMk (continuous_snd.prodMk continuous_fst)
            have hc_real : Continuous (fun p : ℝ × ℝ =>
                iteratedDeriv k (fun t => cylKernelH F ε i j t p.2 p.1 r) (bendLinCLM p.1 a)) := by
              refine (hcont_iter.comp_continuous hmap_cont fun p =>
                ⟨lt_trans (by positivity) (hball_tube a ha_mem p.1).1, mem_univ _⟩).congr fun p => ?_
              have hq : (bendLinCLM p.1 a, p.2, p.1) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ)) :=
                ⟨lt_trans (by positivity) (hball_tube a ha_mem p.1).1, mem_univ _⟩
              rw [iteratedFDerivWithin_of_isOpen hopen hq]
              have hcd_at : ContDiffAt ℝ k (fun q : ℝ × ℝ × ℝ => cylKernelH F ε i j q.1 q.2.1 q.2.2 r)
                  (bendLinCLM p.1 a, p.2, p.1) :=
                (hcd_all.contDiffAt (hopen.mem_nhds hq)).of_le (Nat.cast_le.2 hk)
              have hL := hcd_at.iteratedFDeriv_comp_right
                (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)) (0, p.2, p.1) (bendLinCLM p.1 a)
              simpa [iteratedDeriv_eq_iteratedFDeriv, ContinuousLinearMap.inl_apply] using
                congrArg (fun f => f (fun _ => 1)) hL
            exact (Complex.continuous_ofReal.comp hc_real).mul (by fun_prop))
      have hL_cont : Continuous (fun p : ℝ × ℝ => bendLinCLM p.1) := by
        have h1 : Continuous (fun θ : ℝ => bendLinCLM θ) := by
          unfold bendLinCLM; fun_prop
        exact h1.comp continuous_fst
      have hMk_cont : Continuous (Mk k a) := by
        -- Continuity into `ContinuousMultilinearMap` via evaluation on `E3` (finite dim) or composition
        have hmk_c : Continuous (fun p : ℝ × ℝ =>
            ContinuousMultilinearMap.mkPiRing ℝ (Fin k)
              (iteratedDeriv k (J i j ν p.2 p.1) (bendLinCLM p.1 a))) :=
          (ContinuousMultilinearMap.mkPiRingCLM ℝ (Fin k) ℂ).continuous.comp hJ_cont_p
        refine Continuous.comp (f := fun pair : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℂ × (E3 →L[ℝ] ℝ) =>
            pair.1.compContinuousLinearMap (fun _ => pair.2))
          ?_ (hmk_c.prodMk hL_cont)
        -- `compContinuousLinearMap` is continuous (polynomial in `pair.1` and `pair.2` via finite basis of `E3`)!
        rw [continuous_iff_continuousAt]
        intro ⟨M₀, L₀⟩
        rw [Metric.continuousAt_iff]
        intro ε0 hε0
        have hbound_lip : ∀ (M1 : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℂ) (L1 : E3 →L[ℝ] ℝ),
            ‖M1.compContinuousLinearMap (fun _ => L1) - M₀.compContinuousLinearMap (fun _ => L₀)‖ ≤
              ‖M1 - M₀‖ * ‖L1‖ ^ k +
                ‖M₀‖ * (k : ℝ) * (max ‖L1‖ ‖L₀‖) ^ (k - 1) * ‖L1 - L₀‖ := by
          intro M1 L1
          have hsplit : M1.compContinuousLinearMap (fun _ => L1) -
              M₀.compContinuousLinearMap (fun _ => L₀) =
              (M1 - M₀).compContinuousLinearMap (fun _ => L1) +
                (M₀.compContinuousLinearMap (fun _ => L1) -
                  M₀.compContinuousLinearMap (fun _ => L₀)) := by ext v; simp; ring
          rw [hsplit]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (by simp)
          · refine ContinuousMultilinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
            have htel : M₀ (fun i => L1 (v i)) - M₀ (fun i => L₀ (v i)) =
                ∑ t : Fin k, M₀ (fun i => if i.1 < t.1 then L1 (v i)
                  else if i = t then (L1 - L₀) (v i) else L₀ (v i)) := by
              -- Telescoping sum over `Fin k`
              have haux : ∀ n : ℕ, n ≤ k →
                  M₀ (fun i => if i.1 < n then L1 (v i) else L₀ (v i)) - M₀ (fun i => L₀ (v i)) =
                    ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.1 < n),
                      M₀ (fun i => if i.1 < t.1 then L1 (v i)
                        else if i = t then (L1 - L₀) (v i) else L₀ (v i)) := by
                intro n hn
                induction n with
                | zero => simp
                | succ n ih =>
                    have hfilt : Finset.univ.filter (fun t : Fin k => t.1 < n + 1) =
                        insert ⟨n, hn⟩ (Finset.univ.filter (fun t : Fin k => t.1 < n)) := by
                      ext t; simp [Fin.ext_iff]; omega
                    rw [hfilt, Finset.sum_insert (by simp), ← ih (Nat.le_of_succ_le hn)]
                    set f_cur : Fin k → ℝ := fun i => if i.1 < n + 1 then L1 (v i) else L₀ (v i)
                    set f_prev : Fin k → ℝ := fun i => if i.1 < n then L1 (v i) else L₀ (v i)
                    have hupd : f_cur = Function.update f_prev ⟨n, hn⟩ (L1 (v ⟨n, hn⟩)) := by
                      ext i; simp only [f_cur, f_prev, Function.update]
                      by_cases hi : i = ⟨n, hn⟩
                      · subst hi; simp
                      · simp only [hi, ↓reduceIte]
                        have : i.1 ≠ n := fun h => hi (Fin.ext h)
                        by_cases hlt : i.1 < n
                        · simp [hlt, Nat.lt_succ_of_lt hlt]
                        · have : ¬ i.1 < n + 1 := by omega
                          simp [hlt, this]
                    have hupd2 : f_prev = Function.update f_prev ⟨n, hn⟩ (L₀ (v ⟨n, hn⟩)) := by
                      ext i; simp only [f_prev, Function.update]
                      by_cases hi : i = ⟨n, hn⟩
                      · subst hi; simp
                      · simp [hi]
                    have hdiff_upd : M₀ f_cur - M₀ f_prev =
                        M₀ (Function.update f_prev ⟨n, hn⟩ ((L1 - L₀) (v ⟨n, hn⟩))) := by
                      rw [hupd, hupd2, ← M₀.map_sub, ContinuousLinearMap.sub_apply]
                    have hmatch : Function.update f_prev ⟨n, hn⟩ ((L1 - L₀) (v ⟨n, hn⟩)) =
                        fun i => if i.1 < n then L1 (v i)
                          else if i = ⟨n, hn⟩ then (L1 - L₀) (v i) else L₀ (v i) := by
                      ext i; simp only [f_prev, Function.update]
                      by_cases hi : i = ⟨n, hn⟩
                      · subst hi; simp
                      · simp [hi]
                    rw [← hmatch, ← hdiff_upd]; ring
              simpa using haux k le_rfl
            change ‖M₀ (fun i => L1 (v i)) - M₀ (fun i => L₀ (v i))‖ ≤ _
            rw [htel]
            refine (norm_sum_le _ _).trans ?_
            have hcard : (Finset.univ : Finset (Fin k)).card = k := Fintype.card_fin k
            calc ∑ t : Fin k, ‖M₀ _‖
                ≤ ∑ _t : Fin k, ‖M₀‖ * (max ‖L1‖ ‖L₀‖) ^ (k - 1) * ‖L1 - L₀‖ * ∏ i : Fin k, ‖v i‖ := by
                  refine Finset.sum_le_sum fun t _ => ?_
                  refine (M₀.le_opNorm _).trans ?_
                  have hprod_split : (∏ i : Fin k, ‖if i.1 < t.1 then L1 (v i)
                        else if i = t then (L1 - L₀) (v i) else L₀ (v i)‖) ≤
                      ((max ‖L1‖ ‖L₀‖) ^ (k - 1) * ‖L1 - L₀‖) * ∏ i : Fin k, ‖v i‖ := by
                    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t),
                      ← Finset.mul_prod_erase Finset.univ (fun i => ‖v i‖) (Finset.mem_univ t)]
                    have ht_term : ‖if t.1 < t.1 then L1 (v t)
                        else if t = t then (L1 - L₀) (v t) else L₀ (v t)‖ ≤ ‖L1 - L₀‖ * ‖v t‖ := by
                      simp [(L1 - L₀).le_opNorm]
                    have hrest : ∏ i ∈ Finset.univ.erase t,
                        ‖if i.1 < t.1 then L1 (v i)
                          else if i = t then (L1 - L₀) (v i) else L₀ (v i)‖ ≤
                        (max ‖L1‖ ‖L₀‖) ^ (k - 1) * ∏ i ∈ Finset.univ.erase t, ‖v i‖ := by
                      calc _ ≤ ∏ i ∈ Finset.univ.erase t, (max ‖L1‖ ‖L₀‖ * ‖v i‖) := by
                            refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => ?_
                            have hne : i ≠ t := (Finset.mem_erase.1 hi).1
                            split_ifs
                            · exact (L1.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
                            · exact absurd rfl hne
                            · exact (L₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
                        _ = (max ‖L1‖ ‖L₀‖) ^ (Finset.univ.erase t).card *
                              ∏ i ∈ Finset.univ.erase t, ‖v i‖ := by
                            rw [Finset.prod_mul_distrib, Finset.prod_const]
                        _ = (max ‖L1‖ ‖L₀‖) ^ (k - 1) * ∏ i ∈ Finset.univ.erase t, ‖v i‖ := by
                            rw [Finset.card_erase_of_mem (Finset.mem_univ t), Fintype.card_fin]
                    calc _ ≤ (‖L1 - L₀‖ * ‖v t‖) *
                            ((max ‖L1‖ ‖L₀‖) ^ (k - 1) * ∏ i ∈ Finset.univ.erase t, ‖v i‖) :=
                          mul_le_mul ht_term hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
                      _ = _ := by ring
                  calc ‖M₀‖ * ∏ i : Fin k, _ ≤ ‖M₀‖ * (((max ‖L1‖ ‖L₀‖) ^ (k - 1) * ‖L1 - L₀‖) *
                        ∏ i : Fin k, ‖v i‖) := mul_le_mul_of_nonneg_left hprod_split (norm_nonneg _)
                    _ = _ := by ring
              _ = _ := by simp [hcard]; ring
        set R1 := ‖L₀‖ + 1
        set D1 := R1 ^ k + ‖M₀‖ * (k : ℝ) * R1 ^ (k - 1) + 1
        refine ⟨min 1 (ε0 / (2 * D1)), lt_min one_pos (by positivity), fun {pair} hpair => ?_⟩
        rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hpair
        have hM1 : ‖pair.1 - M₀‖ < ε0 / (2 * D1) := hpair.1.trans_le (min_le_right _ _)
        have hL1 : ‖pair.2 - L₀‖ < ε0 / (2 * D1) := hpair.2.trans_le (min_le_right _ _)
        have hL1_le : ‖pair.2‖ ≤ R1 := by
          have := hpair.2.trans_le (min_le_left _ _)
          calc ‖pair.2‖ ≤ ‖L₀‖ + ‖pair.2 - L₀‖ := norm_le_insert' pair.2 L₀
            _ ≤ ‖L₀‖ + 1 := by linarith
        have hmax_le : max ‖pair.2‖ ‖L₀‖ ≤ R1 := max_le hL1_le (by dsimp only [R1]; linarith)
        rw [dist_eq_norm]
        calc _ ≤ ‖pair.1 - M₀‖ * ‖pair.2‖ ^ k +
                ‖M₀‖ * (k : ℝ) * (max ‖pair.2‖ ‖L₀‖) ^ (k - 1) * ‖pair.2 - L₀‖ :=
              hbound_lip pair.1 pair.2
          _ ≤ (ε0 / (2 * D1)) * R1 ^ k +
                ‖M₀‖ * (k : ℝ) * R1 ^ (k - 1) * (ε0 / (2 * D1)) := by gcongr
          _ = (R1 ^ k + ‖M₀‖ * (k : ℝ) * R1 ^ (k - 1)) * (ε0 / (2 * D1)) := by ring
          _ < D1 * (ε0 / (2 * D1)) := by
              gcongr; dsimp only [D1]; linarith
          _ = ε0 / 2 := by field_simp [(by positivity : D1 ≠ 0)]
          _ < ε0 := half_lt_self hε0
      exact hMk_cont.aestronglyMeasurable
    -- Inductive Fréchet differentiation of `F_entry` under the `(θ, c)` integral on `ball α rα`!
    have hF_iter : ∀ (k : ℕ), k ≤ 5 →
        ContDiffOn ℝ k F_entry (Metric.ball α rα) ∧
        ∀ a ∈ Metric.ball α rα,
          iteratedFDeriv ℝ k F_entry a = (1 / 2 : ℂ) • ∫ p : ℝ × ℝ, Mk k a p ∂μθc := by
      intro k hk
      induction k with
      | zero =>
          have hcont : ContinuousOn F_entry (Metric.ball α rα) := by
            intro a ha_mem
            refine (continuousAt_const.mul (MeasureTheory.continuousAt_of_dominated
              (bound := fun p : ℝ × ℝ => (2 * M * √(π / b)) * rexp (-a * p.2 ^ 2))
              (by filter_upwards [Metric.isOpen_ball.mem_nhds ha_mem] with a' ha'
                  have h := hMk_aesm 0 (Nat.zero_le 5) a' ha'
                  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E3) ℂ
                    Fin.elim0).continuous.comp_aestronglyMeasurable h).congr
                    (Filter.Eventually.of_forall fun p => by simp [Mk]))
              (by filter_upwards [Metric.isOpen_ball.mem_nhds ha_mem] with a' ha'
                  exact Filter.Eventually.of_forall fun p => by
                    have h := hJ_ibp i j ν p.2 p.1 0 (Nat.zero_le 5) (bendLinCLM p.1 a')
                      (hball_tube a' ha' p.1)
                    simp only [iteratedDeriv_zero] at h
                    have hden : (1 : ℝ) ≤ 1 + (2 * π * (p.2 * ν 0 + ν 1 * Real.cos p.1 +
                        ν 2 * Real.sin p.1)) ^ 2 := by positivity
                    exact h.trans (div_le_self (by positivity) hden))
              (by simpa [one_mul] using (integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
                    ((integrable_exp_neg_mul_sq ha).const_mul (2 * M * √(π / b))))
              (Filter.Eventually.of_forall fun p => by
                have hcd0 := (hJ_deriv i j ν p.2 p.1 0 (Nat.zero_le 5)).1.continuousOn
                exact (hcd0.continuousAt (isOpen_Ioo.mem_nhds (hball_tube a ha_mem p.1))).comp
                  (bendLinCLM p.1).continuous.continuousAt))).continuousWithinAt
          refine ⟨contDiffOn_zero.2 hcont, fun a ha_mem => ?_⟩
          ext v
          have hI : Integrable (Mk 0 a) μθc :=
            ((integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
              ((integrable_exp_neg_mul_sq ha).const_mul (2 * M * √(π / b)))).mono'
              (hMk_aesm 0 (Nat.zero_le 5) a ha_mem)
              (Filter.Eventually.of_forall fun p => by
                have h := hMk_norm 0 (Nat.zero_le 5) a ha_mem p
                have hden : (1 : ℝ) ≤ 1 + (2 * π * (p.2 * ν 0 + ν 1 * Real.cos p.1 +
                    ν 2 * Real.sin p.1)) ^ 2 := by positivity
                simpa using h.trans (div_le_self (by positivity) hden))
          rw [iteratedFDeriv_zero_apply, ContinuousMultilinearMap.smul_apply,
            ← ContinuousMultilinearMap.apply_apply (𝕜 := ℝ) (v := v),
            ContinuousLinearMap.integral_comp_comm _ hI]
          simp [F_entry, Mk, smul_eq_mul]
      | succ k ih =>
          obtain ⟨hcd_k, heq_k⟩ := ih (Nat.le_of_succ_le hk)
          have hcurry_diff : ∀ a ∈ Metric.ball α rα,
              HasFDerivAt (iteratedFDeriv ℝ k F_entry)
                ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E3) ℂ)
                  ((1 / 2 : ℂ) • ∫ p : ℝ × ℝ, Mk (k + 1) a p ∂μθc)) a := by
            intro a ha_mem
            obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball a ha_mem
            have hev : iteratedFDeriv ℝ k F_entry =ᶠ[𝓝 a]
                fun a' => (1 / 2 : ℂ) • ∫ p : ℝ × ℝ, Mk k a' p ∂μθc := by
              filter_upwards [Metric.isOpen_ball.mem_nhds ha_mem] with a' ha'; exact heq_k a' ha'
            refine (HasFDerivAt.congr_of_eventuallyEq ?_ hev)
            let curry := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E3) ℂ).toContinuousLinearMap
            have hbound_k1 : Integrable (fun p : ℝ × ℝ =>
                4 ^ (k + 1) * (2 * M * √(π / b)) * rexp (-a * p.2 ^ 2)) μθc := by
              simpa [one_mul] using (integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
                ((integrable_exp_neg_mul_sq ha).const_mul (4 ^ (k + 1) * (2 * M * √(π / b))))
            have hI_k : Integrable (Mk k a) μθc :=
              ((integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
                ((integrable_exp_neg_mul_sq ha).const_mul (4 ^ k * (2 * M * √(π / b))))).mono'
                (hMk_aesm k (Nat.le_of_succ_le hk) a ha_mem)
                (Filter.Eventually.of_forall fun p => by
                  have h := hMk_norm k (Nat.le_of_succ_le hk) a ha_mem p
                  have hden : (1 : ℝ) ≤ 1 + (2 * π * (p.2 * ν 0 + ν 1 * Real.cos p.1 +
                      ν 2 * Real.sin p.1)) ^ 2 := by positivity
                  simpa [one_mul] using h.trans (div_le_self (by positivity) hden))
            have hI_k1 : Integrable (Mk (k + 1) a) μθc :=
              hbound_k1.mono' (hMk_aesm (k + 1) hk a ha_mem)
                (Filter.Eventually.of_forall fun p => by
                  have h := hMk_norm (k + 1) hk a ha_mem p
                  have hden : (1 : ℝ) ≤ 1 + (2 * π * (p.2 * ν 0 + ν 1 * Real.cos p.1 +
                      ν 2 * Real.sin p.1)) ^ 2 := by positivity
                  exact h.trans (div_le_self (by positivity) hden))
            have hd_int := hasFDerivAt_integral_of_dominated_loc_of_deriv_le
              (μ := μθc) (F := fun a' p => Mk k a' p) (F' := fun a' p => curry (Mk (k + 1) a' p))
              (bound := fun p => 4 ^ (k + 1) * (2 * M * √(π / b)) * rexp (-a * p.2 ^ 2))
              (Metric.ball_mem_nhds a hδ)
              (by filter_upwards [Metric.ball_mem_nhds a hδ] with a' ha'
                  exact hMk_aesm k (Nat.le_of_succ_le hk) a' (hsub ha'))
              hI_k
              (curry.continuous.comp_aestronglyMeasurable (hMk_aesm (k + 1) hk a ha_mem))
              (Filter.Eventually.of_forall fun p a' ha' => by
                rw [LinearIsometryEquiv.norm_map]
                have h := hMk_norm (k + 1) hk a' (hsub ha') p
                have hden : (1 : ℝ) ≤ 1 + (2 * π * (p.2 * ν 0 + ν 1 * Real.cos p.1 +
                    ν 2 * Real.sin p.1)) ^ 2 := by positivity
                exact h.trans (div_le_self (by positivity) hden))
              hbound_k1
              (Filter.Eventually.of_forall fun p a' ha' => by
                have htube := hball_tube a' (hsub ha') p.1
                have hcd_J := (hJ_deriv i j ν p.2 p.1 (k + 1) hk).1.contDiffAt
                  (isOpen_Ioo.mem_nhds htube)
                have hdJ : HasDerivAt (iteratedDeriv k (J i j ν p.2 p.1))
                    (iteratedDeriv (k + 1) (J i j ν p.2 p.1) (bendLinCLM p.1 a')) (bendLinCLM p.1 a') := by
                  have h1 := (hcd_J.differentiableAt_iteratedDeriv (by norm_num)).hasDerivAt
                  rwa [← iteratedDeriv_succ] at h1
                have hcomp_lin : HasFDerivAt
                    (fun t => (ContinuousMultilinearMap.mkPiRing ℝ (Fin k)
                        (iteratedDeriv k (J i j ν p.2 p.1) (bendLinCLM p.1 t))).compContinuousLinearMap
                      (fun _ => bendLinCLM p.1))
                    (curry (Mk (k + 1) a' p)) a' := by
                  let compL : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℂ →L[ℝ]
                      ContinuousMultilinearMap ℝ (fun _ : Fin k => E3) ℂ :=
                    ContinuousLinearMap.mk' ℝ
                      (fun M => M.compContinuousLinearMap (fun _ => bendLinCLM p.1))
                      (fun M₁ M₂ => by ext v; simp)
                      (fun c M => by ext v; simp)
                      ⟨4 ^ k, fun M => (ContinuousMultilinearMap.norm_compContinuousLinearMap_le M _).trans (by
                        have : ∏ _ : Fin k, ‖bendLinCLM p.1‖ ≤ 4 ^ k :=
                          (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
                            (fun _ _ => opNorm_bendLinCLM_le p.1)).trans (by simp)
                        simpa [mul_comm] using mul_le_mul_of_nonneg_left this (norm_nonneg M))⟩
                  have h1 := (compL.comp (ContinuousMultilinearMap.mkPiRingCLM ℝ (Fin k) ℂ)).hasFDerivAt.comp a'
                    (hdJ.hasFDerivAt.comp a' (bendLinCLM p.1).hasFDerivAt)
                  refine h1.congr_fderiv ?_
                  ext w v
                  simp [curry, Mk, compL, Fin.prod_univ_succ, smul_smul, mul_comm]
                exact hcomp_lin)
            have hcomm : ∫ p : ℝ × ℝ, curry (Mk (k + 1) a p) ∂μθc =
                curry (∫ p : ℝ × ℝ, Mk (k + 1) a p ∂μθc) :=
              curry.integral_comp_comm hI_k1
            have hsm := (hd_int.2).const_smul (1 / 2 : ℂ)
            rw [hcomm] at hsm
            simpa [map_smul] using hsm
          have heq_succ : ∀ a ∈ Metric.ball α rα,
              iteratedFDeriv ℝ (k + 1) F_entry a = (1 / 2 : ℂ) • ∫ p : ℝ × ℝ, Mk (k + 1) a p ∂μθc := by
            intro a ha_mem
            rw [iteratedFDeriv_succ_eq_comp_left]
            change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E3) ℂ).symm
              (fderiv ℝ (iteratedFDeriv ℝ k F_entry) a) = _
            rw [(hcurry_diff a ha_mem).fderiv, LinearIsometryEquiv.symm_apply_apply]
          have hcont_succ : ContinuousOn (iteratedFDeriv ℝ (k + 1) F_entry) (Metric.ball α rα) := by
            intro a ha_mem
            refine ContinuousWithinAt.congr ?_ (fun a' ha' => (heq_succ a' ha').symm)
              (heq_succ a ha_mem).symm
            refine (continuousAt_const.smul (MeasureTheory.continuousAt_of_dominated
              (bound := fun p : ℝ × ℝ => 4 ^ (k + 1) * (2 * M * √(π / b)) * rexp (-a * p.2 ^ 2))
              (by filter_upwards [Metric.isOpen_ball.mem_nhds ha_mem] with a' ha'
                  exact hMk_aesm (k + 1) hk a' ha')
              (by filter_upwards [Metric.isOpen_ball.mem_nhds ha_mem] with a' ha'
                  exact Filter.Eventually.of_forall fun p => by
                    have h := hMk_norm (k + 1) hk a' ha' p
                    have hden : (1 : ℝ) ≤ 1 + (2 * π * (p.2 * ν 0 + ν 1 * Real.cos p.1 +
                        ν 2 * Real.sin p.1)) ^ 2 := by positivity
                    exact h.trans (div_le_self (by positivity) hden))
              (by simpa [one_mul] using (integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
                    ((integrable_exp_neg_mul_sq ha).const_mul (4 ^ (k + 1) * (2 * M * √(π / b)))))
              (Filter.Eventually.of_forall fun p => by
                have hc_J : ContinuousAt (fun a' => iteratedDeriv (k + 1) (J i j ν p.2 p.1) (bendLinCLM p.1 a')) a :=
                  (((hJ_deriv i j ν p.2 p.1 (k + 1) hk).1.contDiffAt
                    (isOpen_Ioo.mem_nhds (hball_tube a ha_mem p.1))).continuousAt_iteratedDeriv le_rfl).comp
                    (bendLinCLM p.1).continuous.continuousAt
                let compL : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => ℝ) ℂ →L[ℝ]
                    ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E3) ℂ :=
                  ContinuousLinearMap.mk' ℝ
                    (fun M => M.compContinuousLinearMap (fun _ => bendLinCLM p.1))
                    (fun M₁ M₂ => by ext v; simp) (fun c M => by ext v; simp)
                    ⟨4 ^ (k + 1), fun M => (ContinuousMultilinearMap.norm_compContinuousLinearMap_le M _).trans (by
                      have : ∏ _ : Fin (k + 1), ‖bendLinCLM p.1‖ ≤ 4 ^ (k + 1) :=
                        (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
                          (fun _ _ => opNorm_bendLinCLM_le p.1)).trans (by simp)
                      simpa [mul_comm] using mul_le_mul_of_nonneg_left this (norm_nonneg M))⟩
                exact (compL.comp (ContinuousMultilinearMap.mkPiRingCLM ℝ (Fin (k + 1)) ℂ)).continuous.continuousAt.comp
                  hc_J))).continuousWithinAt
          have hcd_succ : ContDiffOn ℝ (k + 1) F_entry (Metric.ball α rα) := by
            rw [contDiffOn_iff_continuousOn_differentiableOn_deriv Metric.isOpen_ball.uniqueDiffOn]
            refine ⟨fun n hn => ?_, fun n hn => ?_⟩
            · have hn' : n ≤ k + 1 := Nat.cast_le.1 hn
              by_cases hnk : n = k + 1
              · subst hnk
                exact hcont_succ.congr fun a ha' => iteratedFDerivWithin_of_isOpen Metric.isOpen_ball ha'
              · exact hcd_k.continuousOn_iteratedFDerivWithin (Nat.cast_le.2 (by omega))
                  Metric.isOpen_ball.uniqueDiffOn
            · have hnle : n ≤ k := Nat.lt_succ_iff.1 (Nat.cast_lt.1 hn)
              by_cases hnk : n = k
              · subst hnk
                intro a ha'
                have hev : iteratedFDerivWithin ℝ k F_entry (Metric.ball α rα) =ᶠ[𝓝 a]
                    iteratedFDeriv ℝ k F_entry := by
                  filter_upwards [Metric.isOpen_ball.mem_nhds ha'] with a' ha''
                  exact iteratedFDerivWithin_of_isOpen Metric.isOpen_ball ha''
                exact ((hcurry_diff a ha').differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
              · exact hcd_k.differentiableOn_iteratedFDerivWithin (Nat.cast_lt.2 (by omega))
                  Metric.isOpen_ball.uniqueDiffOn
          exact ⟨hcd_succ, heq_succ⟩
    have hev_entry : (fun a : E3 =>
        scatCutMatSym F (a 0) (a 1) (a 2) (chiScaleRadius F) (chiScale F)
          (fun μ => psiCut ε μ ^ 2) (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) i j) =ᶠ[𝓝 α]
        F_entry := by
      filter_upwards [Metric.ball_mem_nhds α hrα] with a ha'; exact hF_eq_ball a ha'
    refine ⟨((hF_iter 5 le_rfl).1.contDiffAt (Metric.ball_mem_nhds α hrα)).congr_of_eventuallyEq
      hev_entry, fun k hk => ?_⟩
    rw [hev_entry.iteratedFDeriv_eq, (hF_iter k hk).2 α (Metric.mem_ball_self hrα), norm_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hI_k : Integrable (Mk k α) μθc :=
      ((integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
        ((integrable_exp_neg_mul_sq ha).const_mul (4 ^ k * (2 * M * √(π / b))))).mono'
        (hMk_aesm k hk α (Metric.mem_ball_self hrα))
        (Filter.Eventually.of_forall fun p => by
          have h := hMk_norm k hk α (Metric.mem_ball_self hrα) p
          have hden : (1 : ℝ) ≤ 1 + (2 * π * (p.2 * ν 0 + ν 1 * Real.cos p.1 +
              ν 2 * Real.sin p.1)) ^ 2 := by positivity
          simpa [one_mul] using h.trans (div_le_self (by positivity) hden))
    have hdom_rad : Integrable (fun p : ℝ × ℝ =>
        4 ^ k * (2 * M * √(π / b)) *
          (rexp (-a * p.2 ^ 2) *
            (1 + (2 * π * (p.2 * ν 0 + ν 1 * Real.cos p.1 + ν 2 * Real.sin p.1)) ^ 2)⁻¹)) μθc :=
      ((integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
        ((integrable_exp_neg_mul_sq ha).const_mul (4 ^ k * (2 * M * √(π / b))))).mono'
        (by fun_prop) (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (by positivity), one_mul]
          have h1 : (1 + (2 * π * (p.2 * ν 0 + ν 1 * Real.cos p.1 + ν 2 * Real.sin p.1)) ^ 2)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by positivity)
          calc _ ≤ 4 ^ k * (2 * M * √(π / b)) * (rexp (-a * p.2 ^ 2) * 1) := by gcongr
            _ = _ := by ring)
    have hnorm_le : ‖∫ p : ℝ × ℝ, Mk k α p ∂μθc‖ ≤
        4 ^ k * (2 * M * √(π / b)) *
          ∫ θ in Ioc (0 : ℝ) (2 * π), ∫ c : ℝ,
            rexp (-a * c ^ 2) *
              (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ := by
      calc ‖∫ p : ℝ × ℝ, Mk k α p ∂μθc‖
          ≤ ∫ p : ℝ × ℝ, ‖Mk k α p‖ ∂μθc := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ p : ℝ × ℝ, 4 ^ k * (2 * M * √(π / b)) *
              (rexp (-a * p.2 ^ 2) *
                (1 + (2 * π * (p.2 * ν 0 + ν 1 * Real.cos p.1 + ν 2 * Real.sin p.1)) ^ 2)⁻¹) ∂μθc :=
            integral_mono hI_k.norm hdom_rad fun p => by
              simpa [div_eq_mul_inv, mul_assoc] using hMk_norm k hk α (Metric.mem_ball_self hrα) p
        _ = 4 ^ k * (2 * M * √(π / b)) * ∫ p : ℝ × ℝ,
              rexp (-a * p.2 ^ 2) *
                (1 + (2 * π * (p.2 * ν 0 + ν 1 * Real.cos p.1 + ν 2 * Real.sin p.1)) ^ 2)⁻¹ ∂μθc :=
            integral_const_mul _ _
        _ = _ := by
            congr 1
            exact integral_prod _ (by
              simpa [one_mul] using ((integrableOn_const (by simp : volume (Ioc (0 : ℝ) (2 * π)) < ⊤)).mul_prod
                (integrable_exp_neg_mul_sq ha)).mono' (by fun_prop) (Filter.Eventually.of_forall fun p => by
                  rw [Real.norm_of_nonneg (by positivity), one_mul]
                  exact mul_le_of_le_one_right (Real.exp_pos _).le (inv_le_one_of_one_le₀ (by positivity))))
    have h4pow : (4 : ℝ) ^ k ≤ 4 ^ 5 := pow_le_pow_right₀ (by norm_num) hk
    calc (1 / 2 : ℝ) * ‖∫ p : ℝ × ℝ, Mk k α p ∂μθc‖
        ≤ (1 / 2 : ℝ) * (4 ^ k * (2 * M * √(π / b)) * (Crad / √(1 + ‖ν‖ ^ 2))) := by
          gcongr; exact hnorm_le.trans (mul_le_mul_of_nonneg_left (hrad ν) (by positivity))
      _ = 4 ^ k * (M * √(π / b)) * Crad / √(1 + ‖ν‖ ^ 2) := by ring
      _ ≤ C_entry / √(1 + ‖ν‖ ^ 2) := by dsimp only [C_entry]; gcongr
  -- Lift from the 36 entries `(i, j : Fin 6)` to `cutSymCLM` via `cutSymCLM_eq_sum_matUnit`!
  have hfun_sum : (fun a : E3 => cutSymCLM F (a 0) (a 1) (a 2) ε ν) =
      fun a => ∑ i : Fin 6, ∑ j : Fin 6,
        scatCutMatSym F (a 0) (a 1) (a 2) (chiScaleRadius F) (chiScale F)
          (fun μ => psiCut ε μ ^ 2) (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) i j •
          matUnitCLM i j := funext fun a => cutSymCLM_eq_sum_matUnit F (a 0) (a 1) (a 2) ε ν
  rw [hfun_sum]
  refine ⟨ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (hentry i j).1.smul contDiffAt_const, fun k hk => ?_⟩
  have hiter_sum : ∀ {ι : Type*} (S : Finset ι) (g : ι → E3 → (S6 →L[ℂ] S6)),
      (∀ x ∈ S, ContDiffAt ℝ k (g x) α) →
      iteratedFDeriv ℝ k (fun a => ∑ x ∈ S, g x a) α = ∑ x ∈ S, iteratedFDeriv ℝ k (g x) α := by
    intro ι S g hg
    classical
    induction S using Finset.induction_on with
    | empty => simp [iteratedFDeriv_const_of_ne]
    | insert x s hx ih =>
        have h1 := hg x (Finset.mem_insert_self x s)
        have h2 : ContDiffAt ℝ k (fun a => ∑ y ∈ s, g y a) α :=
          ContDiffAt.sum fun y hy => hg y (Finset.mem_insert_of_mem hy)
        have heq : (fun a => ∑ y ∈ insert x s, g y a) = fun a => g x a + ∑ y ∈ s, g y a := by
          ext a; exact Finset.sum_insert hx
        rw [heq, iteratedFDeriv_add h1 h2, Finset.sum_insert hx,
          ih fun y hy => hg y (Finset.mem_insert_of_mem hy)]
  rw [hiter_sum _ _ (fun i _ => ContDiffAt.sum fun j _ =>
    ((hentry i j).1.of_le (Nat.cast_le.2 hk)).smul contDiffAt_const)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin 6, ‖iteratedFDeriv ℝ k (fun a => ∑ j : Fin 6, _ • matUnitCLM i j) α‖
      ≤ ∑ _i : Fin 6, (6 * (C_entry / √(1 + ‖ν‖ ^ 2))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hiter_sum _ _ (fun j _ => ((hentry i j).1.of_le (Nat.cast_le.2 hk)).smul contDiffAt_const)]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin 6, ‖iteratedFDeriv ℝ k (fun a => _ • matUnitCLM i j) α‖
            ≤ ∑ _j : Fin 6, (C_entry / √(1 + ‖ν‖ ^ 2)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hclm := ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
                (matUnitCLM i j)).restrictScalars ℝ)
              have hcomp : (fun a : E3 =>
                  scatCutMatSym F (a 0) (a 1) (a 2) (chiScaleRadius F) (chiScale F)
                    (fun μ => psiCut ε μ ^ 2) (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) i j •
                    matUnitCLM i j) =
                  hclm ∘ (fun a : E3 =>
                    scatCutMatSym F (a 0) (a 1) (a 2) (chiScaleRadius F) (chiScale F)
                      (fun μ => psiCut ε μ ^ 2) (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) i j) := by
                ext a; simp [hclm]
              rw [hcomp, hclm.iteratedFDeriv_comp_left ((hentry i j).1.of_le (Nat.cast_le.2 hk))]
              have hnorm_clm : ‖hclm‖ ≤ 1 := by
                refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
                simp only [hclm, ContinuousLinearMap.restrictScalars_apply,
                  ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, norm_smul,
                  one_mul]
                exact mul_le_of_le_one_right (norm_nonneg z) (opNorm_matUnitCLM_le i j)
              exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le hclm _).trans
                ((mul_le_mul hnorm_clm ((hentry i j).2 k hk) (norm_nonneg _) zero_le_one).trans
                  (by rw [one_mul]))
          _ = 6 * (C_entry / √(1 + ‖ν‖ ^ 2)) := by simp
    _ = C₅ / √(1 + ‖ν‖ ^ 2) := by simp [C₅]; ring

end BendSymbolDerivs

end MathlibExt.Analysis.Scattering.ScatBendCylDeriv3D
