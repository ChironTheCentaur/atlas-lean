/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatCutOpL23D
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Cylindrical-Radon Decay & Cylindrical Representation of `cutSymCLM` (`P3-C2a`, Part 1)

Proves the analytic building blocks consumed by `ScatScaleBendDeriv3D` and `ScatScaleBendEFrame3D`:
1. **`cyl_radon_decay_le`:** elementary real 1D calculus (`arctan`, `u = cos θ`, `x e^{-a x²/4}`)
   giving `O(1 / √(1 + ‖ν‖²))` decay of the cylindrical Lorentzian-Gaussian Radon integral.
2. **`scatCutMatSym_eq_cyl_integral` & `chiMoment_div_deriv_bound_N`:** cylindrical physical-space
   representation of `scatCutMatSym` (`Δ = (r c, r cos θ, r sin θ)`, canceling `1 / r²` identically
   and extending `C^∞` across `r = 0` via `cylKernelH_flip`), arbitrary-order `C^N` bounds for
   `chiMoment / κ`, `continuous_cutSymCLM_nu`, `bendLinCLM`, and `matUnitCLM`.

No mathematical novelty is claimed; this supports the frozen-coefficient parameter-freezing step
of Stefanov–Uhlmann–Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal FourierTransform ContDiff

namespace MathlibExt.Analysis.Scattering.ScatBendCylDeriv3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (frozenNormalKernel
  kernelTensorVec kernelTensorVec_neg chiMoment e3ToProd e3ToProd_symm_apply
  volume_preserving_e3ToProd)
open MathlibExt.Analysis.Scattering.ScatCutKernelFourier3D (psiCut psiCut_eq_one psiCut_eq_zero
  psiCut_nonneg psiCut_le_one psiCut_even contDiff_psiCut chiScaleRadius chiScale
  cutNormalKernel scatCutMatSym fourier_cutNormalKernel integrable_cutNormalKernel)
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (S6)
open MathlibExt.Analysis.Scattering.ScatCutOpL23D (cutSymCLM continuous_cutSymCLM)

/-! ## Section 1: Elementary Cylindrical-Radon `O(1 / √(1 + ‖ν‖²))` Decay -/

section CylRadon

/-- Exact Lorentzian integral `∫_ℝ (1 + (a t + b)²)⁻¹ dt = π / |a|` for `a ≠ 0`. -/
lemma integral_inv_one_add_sq_affine {a b : ℝ} (_ha : a ≠ 0) :
    ∫ t : ℝ, (1 + (a * t + b) ^ 2)⁻¹ = π / |a| := by
  have h1 : ∫ t : ℝ, (1 + (a * t + b) ^ 2)⁻¹ = |a|⁻¹ * ∫ u : ℝ, (1 + u ^ 2)⁻¹ := by
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun u : ℝ => (1 + u ^ 2)⁻¹) b
    have hmul := Measure.integral_comp_mul_left (fun u : ℝ => (1 + (u + b) ^ 2)⁻¹) a
    simp only [smul_eq_mul, abs_inv] at hmul
    simpa [hshift] using hmul
  rw [h1, integral_univ_inv_one_add_sq, inv_mul_eq_div]

/-- Elementary inequality `x · exp (-a x² / 4) ≤ 1 / √a` for `a > 0, x ≥ 0`. -/
lemma mul_exp_neg_sq_le {a x : ℝ} (ha : 0 < a) (_hx : 0 ≤ x) :
    x * rexp (-a * x ^ 2 / 4) ≤ 1 / √a := by
  have hsq : 0 ≤ (√a * x - 2) ^ 2 := sq_nonneg _
  have hlin : √a * x ≤ 1 + a * x ^ 2 / 4 := by
    have h1 : (√a * x) ^ 2 = a * x ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.le]
    nlinarith
  have hexp : 1 + a * x ^ 2 / 4 ≤ rexp (a * x ^ 2 / 4) := by
    linarith [Real.add_one_le_exp (a * x ^ 2 / 4)]
  have hpos : 0 < rexp (a * x ^ 2 / 4) := Real.exp_pos _
  rw [show -a * x ^ 2 / 4 = -(a * x ^ 2 / 4) by ring, Real.exp_neg,
    le_div_iff₀ (Real.sqrt_pos.2 ha)]
  rw [mul_comm, ← mul_assoc, mul_inv_le_iff₀ hpos, one_mul]
  exact hlin.trans hexp

/-- A pointwise bound `0 ≤ F θ ≤ B` integrates over `Ioc u v` to `(v - u) * B`; no integrability
of `F` is needed (`integral_mono_of_nonneg`). -/
lemma setIntegral_Ioc_le_of_le {F : ℝ → ℝ} {B u v : ℝ} (huv : u ≤ v) (h0 : ∀ θ, 0 ≤ F θ)
    (h : ∀ θ, F θ ≤ B) : ∫ θ in Ioc u v, F θ ≤ (v - u) * B := by
  have h1 : ∫ θ in Ioc u v, F θ ≤ ∫ _θ in Ioc u v, B :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall h0)
      (integrableOn_const (by simp [Real.volume_Ioc])) (Filter.Eventually.of_forall h)
  rwa [setIntegral_const, Real.volume_real_Ioc_of_le huv, smul_eq_mul] at h1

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
    rw [hu1, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hInt _ _) (hInt _ _)]
    rw [hu2, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hInt _ _) (hInt _ _)]
    rw [hu3, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hInt _ _) (hInt _ _)]
    rw [hu4, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hInt _ _) (hInt _ _)]
  -- On non-degenerate regions `|cos θ| ≥ 1/√2 > 0.7`, `|α + R cos θ| ≥ R / 5`
  have hsqrt2 : (707 : ℝ) / 1000 ≤ √2 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  -- On `[π/4, 3π/4]`: `sin θ ≥ √2 / 2 ≥ 1/2`, change variable `u = cos θ` (`du = -sin θ dθ`)
  have hmid_pos : ∫ θ in Ioc (π / 4) (3 * π / 4), f θ ≤ 1 / R := by
    have hle : ∫ θ in Ioc (π / 4) (3 * π / 4), f θ ≤
        2 * ∫ θ in (π / 4)..(3 * π / 4), f θ * Real.sin θ := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hInt _ _)
        (((hf_cont.mul Real.continuous_sin).const_mul 2).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self) measurableSet_Ioc fun θ hθ => ?_
      have hsin : (1 / 2 : ℝ) ≤ Real.sin θ := by
        have h1 : √2 / 2 ≤ Real.sin θ := by
          rcases le_total θ (π / 2) with hle' | hge'
          · have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle' hθ.1.le
            rwa [Real.sin_pi_div_four] at this
          · have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 4) (y := π - θ)
              (by linarith) (by linarith) (by linarith [hθ.2])
            rwa [Real.sin_pi_div_four, Real.sin_pi_sub] at this
        linarith
      have hf0 : 0 ≤ f θ := by unfold f; positivity
      nlinarith
    have hsub : ∫ θ in (π / 4)..(3 * π / 4), f θ * Real.sin θ =
        ∫ u in (Real.cos (3 * π / 4))..(Real.cos (π / 4)), (1 + (2 * π * (α + R * u)) ^ 2)⁻¹ := by
      have hc := intervalIntegral.integral_comp_mul_deriv (a := π / 4) (b := 3 * π / 4)
        (f := Real.cos) (f' := fun θ => -Real.sin θ)
        (g := fun u : ℝ => (1 + (2 * π * (α + R * u)) ^ 2)⁻¹)
        (fun θ _ => Real.hasDerivAt_cos θ) Real.continuous_sin.neg.continuousOn
        (Continuous.inv₀ (by fun_prop) fun u => by positivity)
      have hneg : ∫ θ in (π / 4)..(3 * π / 4), f θ * Real.sin θ =
          -(∫ θ in (π / 4)..(3 * π / 4),
            ((fun u : ℝ => (1 + (2 * π * (α + R * u)) ^ 2)⁻¹) ∘ Real.cos) θ * -Real.sin θ) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun θ _ => ?_; simp only [f, Function.comp]; ring
      rw [hneg, hc, ← intervalIntegral.integral_symm]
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
        exact MeasureTheory.setIntegral_le_integral hint_all
          (Filter.Eventually.of_forall fun u => by positivity)
      refine hmono.trans ?_
      rw [integral_inv_one_add_sq_affine (by positivity), abs_of_pos (by positivity)]
      have : π / (2 * π * R) = 1 / (2 * R) := by field_simp [hpi.ne', hR0.ne']
      linarith
    rw [hsub] at hle
    have h2R : 2 * (1 / (2 * R)) = 1 / R := by field_simp
    linarith
  -- By evenness `f (-θ) = f θ`, the `[-3π/4, -π/4]` piece equals `[π/4, 3π/4]`
  have hmid_neg : ∫ θ in Ioc (-3 * π / 4) (-π / 4), f θ ≤ 1 / R := by
    have heven : ∀ θ, f (-θ) = f θ := fun θ => by simp [f, Real.cos_neg]
    have heq : ∫ θ in Ioc (-3 * π / 4) (-π / 4), f θ = ∫ θ in Ioc (π / 4) (3 * π / 4), f θ := by
      rw [← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_of_le (by linarith)]
      have h2 := intervalIntegral.integral_comp_neg (a := π / 4) (b := 3 * π / 4) (f := f)
      rw [show (-3 * π / 4 : ℝ) = -(3 * π / 4) by ring, show (-π / 4 : ℝ) = -(π / 4) by ring, ← h2]
      exact intervalIntegral.integral_congr fun θ _ => heven θ
    rw [heq]; exact hmid_pos
  -- On the three far intervals (`|cos θ| ≥ √2/2`, total length `π`),
  -- `|α + R cos θ| ≥ 0.207 R`, so `f θ ≤ 5 / (8 R²)` and `π · 5 / (8 R²) ≤ 4 / R`.
  have hfar_tight : ∀ θ, 707 / 1000 ≤ |Real.cos θ| → f θ ≤ 5 / (8 * R ^ 2) := by
    intro θ hc
    have hlow : (207 / 1000) * R ≤ |α + R * Real.cos θ| := by
      have h1 : |R * Real.cos θ| - |α| ≤ |α + R * Real.cos θ| := by
        have := abs_sub_abs_le_abs_sub (R * Real.cos θ) (-α)
        simpa [sub_neg_eq_add, add_comm] using this
      rw [abs_mul, abs_of_pos hR0] at h1
      have := mul_le_mul_of_nonneg_left hc hR0.le
      linarith
    have harg : (129 / 100) * R ≤ |2 * π * (α + R * Real.cos θ)| := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have hpi3 : (3.14 : ℝ) < π := Real.pi_gt_d2
      have := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 2 * π)
      nlinarith [mul_pos hR0 (sub_pos.2 hpi3)]
    have hsq : (8 / 5) * R ^ 2 ≤ (2 * π * (α + R * Real.cos θ)) ^ 2 := by
      rw [← sq_abs (2 * π * (α + R * Real.cos θ))]; nlinarith
    have hden : (8 / 5) * R ^ 2 ≤ 1 + (2 * π * (α + R * Real.cos θ)) ^ 2 := by linarith
    rw [le_div_iff₀ (by positivity)]
    have h1 : f θ ≤ ((8 / 5) * R ^ 2)⁻¹ := inv_anti₀ (by positivity) hden
    have h2 : ((8 / 5 : ℝ) * R ^ 2)⁻¹ * (8 * R ^ 2) = 5 := by field_simp [hR0.ne']
    calc f θ * (8 * R ^ 2) ≤ ((8 / 5) * R ^ 2)⁻¹ * (8 * R ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 5 := h2
  have hcos_abs : ∀ θ, θ ∈ Ioc (-π) (-3 * π / 4) ∪ Ioc (-π / 4) (π / 4) ∪ Ioc (3 * π / 4) π →
      707 / 1000 ≤ |Real.cos θ| := by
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
        have habs : |θ| ≤ π / 4 := abs_le.2 ⟨by linarith [h2.1], h2.2⟩
        have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith) habs
        rw [Real.cos_abs, Real.cos_pi_div_four] at this
        exact this
      have := le_abs_self (Real.cos θ); linarith
    · have hle : Real.cos θ ≤ -(√2 / 2) := by
        have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) h3.2 h3.1.le
        rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four] at this
        exact this
      have := neg_le_abs (Real.cos θ); linarith
  have hpiece : ∀ a b : ℝ, a ≤ b → (∀ θ ∈ Ioc a b, 707 / 1000 ≤ |Real.cos θ|) →
      ∫ θ in Ioc a b, f θ ≤ (b - a) * (5 / (8 * R ^ 2)) := by
    intro a b hab hc
    have h1 := setIntegral_mono_on (hInt a b)
      (integrableOn_const (C := 5 / (8 * R ^ 2)) measure_Ioc_lt_top.ne) measurableSet_Ioc
      fun θ hθ => hfar_tight θ (hc θ hθ)
    simpa [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hab)] using h1
  have hp1 := hpiece (-π) (-3 * π / 4) (by linarith) fun θ hθ => hcos_abs θ (Or.inl (Or.inl hθ))
  have hp2 := hpiece (-π / 4) (π / 4) (by linarith) fun θ hθ => hcos_abs θ (Or.inl (Or.inr hθ))
  have hp3 := hpiece (3 * π / 4) π (by linarith) fun θ hθ => hcos_abs θ (Or.inr hθ)
  have hpi4 : π ≤ 3.2 := lt_trans Real.pi_lt_d2 (by norm_num) |>.le
  have hfar_sum : π * (5 / (8 * R ^ 2)) ≤ 4 / R := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hR0]
    nlinarith
  have hsum3 : (-3 * π / 4 - -π) * (5 / (8 * R ^ 2)) + (π / 4 - -π / 4) * (5 / (8 * R ^ 2)) +
      (π - 3 * π / 4) * (5 / (8 * R ^ 2)) = π * (5 / (8 * R ^ 2)) := by ring
  have h6 : 1 / R + 1 / R + 4 / R = 6 / R := by ring
  linarith [hsplit, hmid_pos, hmid_neg, hp1, hp2, hp3, hfar_sum]

/-- The inner Gaussian-Lorentzian integral over any set `S` is continuous in `θ` (dominated by the
Gaussian). -/
lemma continuous_inner_lorentz {a : ℝ} (ha : 0 < a) (ν : E3) (S : Set ℝ) :
    Continuous fun θ => ∫ c in S, rexp (-a * c ^ 2) *
      (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ := by
  refine continuous_of_dominated (bound := fun c => rexp (-a * c ^ 2))
    (fun θ => Continuous.aestronglyMeasurable
      ((by fun_prop : Continuous fun c : ℝ => rexp (-a * c ^ 2)).mul
        (Continuous.inv₀ (by fun_prop) fun c => by positivity)))
    (fun θ => Filter.Eventually.of_forall fun c => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le
        (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))))
    (integrable_exp_neg_mul_sq ha).integrableOn
    (Filter.Eventually.of_forall fun c =>
      continuous_const.mul (Continuous.inv₀ (by fun_prop) fun θ => by positivity))

/-- **Cylindrical-Radon `O(1 / √(1 + ‖ν‖²))` decay theorem (100% real, elementary):**
for every `a > 0` there is an explicit constant `C_rad a > 0` such that for every `ν : E3`,
`∫ θ in Ioc 0 (2π), ∫ c : ℝ, exp (-a c²) / (1 + (2π (c ν₀ + ν₁ cos θ + ν₂ sin θ))²) ≤
  C_rad a / √(1 + ‖ν‖²)`. -/
theorem cyl_radon_decay_le_explicit {a : ℝ} (ha : 0 < a) (ν : E3) :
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
          inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
        exact mul_le_of_le_one_right (Real.exp_pos _).le hinv
      · exact mul_le_of_le_one_right (Real.exp_pos _).le
          (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))
    have htot : ∫ θ in Ioc (0 : ℝ) (2 * π),
        ∫ c : ℝ, rexp (-a * c ^ 2) *
          (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
        2 * π * √(π / a) := by
      have h1 := setIntegral_Ioc_le_of_le (le_of_lt (by positivity : (0 : ℝ) < 2 * π))
        (fun θ => integral_nonneg fun c => by positivity) hinner
      simpa using h1
    refine htot.trans ?_
    rw [le_div_iff₀ hsq_pos]
    have h0 : 0 ≤ 12 * √(π / a) + 2 * π / √a + 4 * π := by positivity
    have hm := mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ 2 * π * √(π / a))
    have hC : C = 4 * π * √(π / a) + 12 * √(π / a) + 2 * π / √a + 4 * π := rfl
    linarith [hm, hC, h0]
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
            fun c =>
              (1 + (2 * π * ν 0 * c + 2 * π * (ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ := by
          funext c; congr 2; ring
        have h1 : ∫ c : ℝ, rexp (-a * c ^ 2) *
            (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
            ∫ c : ℝ,
              (1 + (2 * π * ν 0 * c + 2 * π * (ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ := by
          refine integral_mono ?_ hlor fun c => ?_
          · refine hGint.mono' (by fun_prop) (Filter.Eventually.of_forall fun c => ?_)
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_of_le_one_right (Real.exp_pos _).le
              (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))
          · have hc := congrFun heq c
            simp only at hc
            rw [← hc]
            exact mul_le_of_le_one_left (by positivity)
              (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg c]))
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
        have h1 := setIntegral_Ioc_le_of_le (le_of_lt (by positivity : (0 : ℝ) < 2 * π))
          (fun θ => integral_nonneg fun c => by positivity) hinner
        simpa [div_eq_mul_inv] using h1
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
      -- Split `c ∈ ℝ` into `S₁ = {c | |c * ν 0| ≤ R / 2}` (via `integral_cos_lorentzian_le`)
      -- and `S₂ = S₁ᶜ` (Gaussian tail + `c`-Lorentzian via `mul_exp_neg_sq_le`).
      set S₁ : Set ℝ := {c | |c * ν 0| ≤ R / 2}
      set S₂ : Set ℝ := S₁ᶜ
      have hS₁m : MeasurableSet S₁ :=
        (isClosed_le (continuous_id.mul continuous_const).abs continuous_const).measurableSet
      -- `S₁`: Fubini + `integral_cos_lorentzian_le` gives `≤ (6 / R) * √(π / a)`;
      -- `S₂`: Gaussian tail + `c`-Lorentzian + `mul_exp_neg_sq_le` gives `≤ π / (√a * R)`.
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
            dsimp only [Function.uncurry]
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_of_le_one_right (Real.exp_pos _).le
              (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))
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
            -- Use periodicity on `[0, 2π]` -> `[-π, π]`!
            have hper2 : Function.Periodic (fun u : ℝ =>
                (1 + (2 * π * (c * ν 0 + R * Real.cos u)) ^ 2)⁻¹) (2 * π) := fun u => by
              simp [Real.cos_add_two_pi]
            have h2 := hper2.intervalIntegral_add_eq (-π) (-θ₀)
            rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * π),
              ← intervalIntegral.integral_of_le (by linarith : -π ≤ π)]
            rw [intervalIntegral.integral_comp_sub_right
              (fun u => (1 + (2 * π * (c * ν 0 + R * Real.cos u)) ^ 2)⁻¹) θ₀]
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
            integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun c => mul_nonneg (Real.exp_pos _).le
                (integral_nonneg fun _ => by positivity))
              (hGint.mul_const (6 / R)).integrableOn
              ((ae_restrict_iff' hS₁m).2 (Filter.Eventually.of_forall fun c hc =>
                mul_le_mul_of_nonneg_left (hθ_le c hc) (Real.exp_pos _).le))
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
            ext c
            simp only [S₂, S₁, mem_compl_iff, mem_ofPred_eq, h0, mul_zero, abs_zero,
              mem_empty_iff_false, iff_false, not_not]
            positivity
          rw [hempty]
          simp only [Measure.restrict_empty, integral_zero_measure, integral_zero]
          positivity
        · have hν0_pos : 0 < |ν 0| := abs_pos.2 h0
          have hinner₂ : ∀ θ, ∫ c in S₂, rexp (-a * c ^ 2) *
              (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
              1 / (2 * √a * R) := by
            intro θ
            have hlor : Integrable (fun c : ℝ =>
                (1 + (2 * π * ν 0 * c + 2 * π * (ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹) :=
              (integrable_inv_one_add_sq.comp_add_right _).comp_mul_left'
                (mul_ne_zero (by positivity) h0)
            have h1 : ∫ c in S₂, rexp (-a * c ^ 2) *
                (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
                rexp (-a * (R / |ν 0|) ^ 2 / 4) *
                  ∫ c : ℝ,
                    (1 + (2 * π * ν 0 * c +
                      2 * π * (ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ := by
              rw [← integral_const_mul]
              have hsub : ∫ c in S₂, rexp (-a * c ^ 2) *
                  (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
                  ∫ c in S₂, rexp (-a * (R / |ν 0|) ^ 2 / 4) *
                    (1 + (2 * π * ν 0 * c +
                      2 * π * (ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ := by
                refine setIntegral_mono_on ?_ (hlor.const_mul _).integrableOn hS₁m.compl
                  fun c hc => ?_
                · refine hGint.integrableOn.mono' (by fun_prop)
                    (Filter.Eventually.of_forall fun c => ?_)
                  rw [Real.norm_of_nonneg (by positivity)]
                  exact mul_le_of_le_one_right (Real.exp_pos _).le
                    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))
                · have hgt : R / 2 < |c * ν 0| := not_le.1 hc
                  have hc_ge : R / (2 * |ν 0|) < |c| := by
                    rw [abs_mul] at hgt; rw [div_lt_iff₀ (by positivity)]; nlinarith
                  have hcsq : (R / |ν 0|) ^ 2 / 4 ≤ c ^ 2 := by
                    rw [← sq_abs c]
                    have : (R / (2 * |ν 0|)) ^ 2 ≤ |c| ^ 2 :=
                      pow_le_pow_left₀ (by positivity) hc_ge.le 2
                    linarith [show (R / (2 * |ν 0|)) ^ 2 = (R / |ν 0|) ^ 2 / 4 by ring]
                  have hexp : rexp (-a * c ^ 2) ≤ rexp (-a * (R / |ν 0|) ^ 2 / 4) :=
                    Real.exp_le_exp.2 (by nlinarith)
                  have heq : (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2 =
                      (2 * π * ν 0 * c +
                        2 * π * (ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2 := by ring
                  rw [heq]; exact mul_le_mul_of_nonneg_right hexp (by positivity)
              exact hsub.trans (MeasureTheory.setIntegral_le_integral (hlor.const_mul _)
                (Filter.Eventually.of_forall fun c => by positivity))
            refine h1.trans ?_
            rw [integral_inv_one_add_sq_affine (mul_ne_zero (by positivity) h0), abs_mul,
              abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
            have hcancel : rexp (-a * (R / |ν 0|) ^ 2 / 4) * (π / (2 * π * |ν 0|)) =
                (1 / (2 * R)) * ((R / |ν 0|) * rexp (-a * (R / |ν 0|) ^ 2 / 4)) := by
              field_simp [hpi.ne', hR0.ne', hν0_pos.ne']
            rw [hcancel]
            have hbound := mul_exp_neg_sq_le ha (show (0 : ℝ) ≤ R / |ν 0| by positivity)
            calc (1 / (2 * R)) * ((R / |ν 0|) * rexp (-a * (R / |ν 0|) ^ 2 / 4))
                ≤ (1 / (2 * R)) * (1 / √a) := by gcongr
              _ = 1 / (2 * √a * R) := by field_simp [hR0.ne', (Real.sqrt_pos.2 ha).ne']
          have h2 := setIntegral_Ioc_le_of_le (le_of_lt (by positivity : (0 : ℝ) < 2 * π))
            (fun θ => integral_nonneg fun c => by positivity) hinner₂
          have h3 : (2 * π - 0) * (1 / (2 * √a * R)) = π / (√a * R) := by
            rw [sub_zero]; field_simp [hR0.ne', (Real.sqrt_pos.2 ha).ne']
          linarith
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
              exact mul_le_of_le_one_right (Real.exp_pos _).le
                (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))))
          rw [← integral_add_compl hS₁m hintc]
        · exact (continuous_inner_lorentz ha ν S₁).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        · exact (continuous_inner_lorentz ha ν S₂).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [htot_eq]
      have hsum : 6 * √(π / a) / R + π / (√a * R) ≤ C / √(1 + ‖ν‖ ^ 2) := by
        rw [le_div_iff₀ hsq_pos]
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
          calc _ ≤ (6 * √(π / a) / R + π / (√a * R)) * (2 * R) := by gcongr
            _ = 12 * √(π / a) + 2 * π / √a := h1'
        simp only [C]
        linarith [show (0 : ℝ) ≤ 4 * π * √(π / a) + 4 * π by positivity]
      linarith [hS₁_bound, hS₂_bound, hsum]

/-- `cyl_radon_decay_le` in the form its consumers use: some `C > 0` works for every `ν`. -/
theorem cyl_radon_decay_le {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ ν : E3,
      ∫ θ in Ioc (0 : ℝ) (2 * π),
        ∫ c : ℝ, rexp (-a * c ^ 2) *
          (1 + (2 * π * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ)) ^ 2)⁻¹ ≤
        C / √(1 + ‖ν‖ ^ 2) :=
  ⟨4 * π * √(π / a) + 12 * √(π / a) + 2 * π / √a + 4 * π, by positivity,
    cyl_radon_decay_le_explicit ha⟩

end CylRadon


/-! ## Section 2: Cylindrical Representation & `O(1 / √(1 + ‖ν‖²))` Bend-Derivative Bounds -/

section BendSymbolDerivs

/-- Cylindrical kernel density `H(F, ε, i, j, κ, c, θ, r)`: smooth on `(0, ∞) × ℝ × ℝ × ℝ`,
representing `r² · cutNormalKernel` at `Δ = (r c, r cos θ, r sin θ)` for both `r > 0`
and `r < 0`. -/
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
    dsimp only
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
    rw [Complex.real_smul, Complex.ofReal_neg]; exact hB
  have hnorm2 : (2 * π * σ) ^ 2 * ‖I‖ ≤ ∫ r : ℝ, |f'' r| := by
    have h1 := congrArg (‖·‖) hibp2
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)] at h1
    rw [h1]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Continuity of `ν ↦ cutSymCLM F (α 0) (α 1) (α 2) ε ν` for any `α` in the open tube. -/
theorem continuous_cutSymCLM_nu {F κ_min κ_max ε : ℝ} (hF : 1 ≤ F) (hκmin : 0 < κ_min)
    (_hκle : κ_min ≤ κ_max) (hε : 0 < ε) {α : E3}
    (hα : ∀ θ, κ_min / 2 ≤ bendForm (α 0) (α 1) (α 2) (Real.cos θ) (Real.sin θ) ∧
      bendForm (α 0) (α 1) (α 2) (Real.cos θ) (Real.sin θ) ≤ 2 * κ_max) :
    Continuous (fun ν : E3 => cutSymCLM F (α 0) (α 1) (α 2) ε ν) :=
  continuous_cutSymCLM hF (half_pos hκmin) hε hα

/-- Elementary polynomial-times-Gaussian bound via `Real.pow_div_factorial_le_exp`. -/
lemma one_add_abs_pow_mul_exp_neg_sq_le (n : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (1 + |x|) ^ n * rexp (-a * x ^ 2) ≤ (2 + a⁻¹) ^ n * (n.factorial : ℝ) * rexp 1 := by
  have h1 : 1 + |x| ≤ (2 + a⁻¹) * (1 + a * x ^ 2) := by
    have hax : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
    have h2 : 1 + |x| ≤ 2 + x ^ 2 := by linarith
    have h3 : (2 + a⁻¹) * (1 + a * x ^ 2) = 2 + a⁻¹ + (2 * a + 1) * x ^ 2 := by
      field_simp [ha.ne']
    rw [h3]
    nlinarith [inv_pos.2 ha, sq_nonneg x]
  have hpow : (1 + |x|) ^ n ≤ (2 + a⁻¹) ^ n * (1 + a * x ^ 2) ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 n
  have hexp : (1 + a * x ^ 2) ^ n * rexp (-a * x ^ 2) ≤ (n.factorial : ℝ) * rexp 1 := by
    have hle := Real.pow_div_factorial_le_exp (1 + a * x ^ 2) (by positivity) n
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hmul : (1 + a * x ^ 2) ^ n ≤ (n.factorial : ℝ) * rexp (1 + a * x ^ 2) :=
      ((div_le_iff₀ hfac).1 hle).trans_eq (mul_comm _ _)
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
    abs_of_nonneg (sq_nonneg (psiCut ε (c - κ * r)))]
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
      dsimp only [b]; nlinarith [mul_nonneg (mul_nonneg hF.le (sq_nonneg r)) (sub_nonneg.2 hκlo)]
    have hid : -F * (c ^ 2 / (2 * κ) + κ * r ^ 2 / 2) =
        -(F * (c ^ 2 / (2 * κ)) + F * (κ * r ^ 2 / 2)) := by ring
    have hid2 : -2 * a * c ^ 2 + -2 * b * r ^ 2 = -(2 * a * c ^ 2 + 2 * b * r ^ 2) := by ring
    rw [hid, hid2]; linarith
  have h3 := abs_kernelTensorVec_le (c - κ * r) θ i
  have h4 := abs_kernelTensorVec_le (c + κ * r) θ j
  have h5 : psiCut ε (c - κ * r) ^ 2 ≤ 1 := ScatCutKernelFourier3D.psiCut_sq_le_one ε _
  have hcr : ∀ s : ℝ, |s| = 1 →
      1 + |c + s * (κ * r)| ≤ (1 + 4 * κ_max) * (1 + |c|) * (1 + |r|) := by
    intro s hs
    have hab : |c + s * (κ * r)| ≤ |c| + 4 * κ_max * |r| := by
      calc |c + s * (κ * r)| ≤ |c| + |s * (κ * r)| := abs_add_le _ _
        _ = |c| + |s| * (|κ| * |r|) := by rw [abs_mul, abs_mul]
        _ = |c| + κ * |r| := by rw [hs, one_mul, abs_of_pos hκ0]
        _ ≤ |c| + 4 * κ_max * |r| := by gcongr
    nlinarith [mul_nonneg (abs_nonneg c) (abs_nonneg r), mul_nonneg hκmax.le (abs_nonneg r),
      mul_nonneg hκmax.le (abs_nonneg c),
      mul_nonneg (mul_nonneg hκmax.le (abs_nonneg c)) (abs_nonneg r)]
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
    simp only [← Real.exp_add]; congr 1; ring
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
      chiMoment F (chiScaleRadius F) (chiScale F)
        (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) := by
    unfold chiMoment
    have hS : -chiScaleRadius F ≤ chiScaleRadius F ∨ chiScaleRadius F ≤ -chiScaleRadius F :=
      le_total _ _
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ lam => chiScale F lam ^ 2 *
        rexp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)))) ?_
        (-chiScaleRadius F) (chiScaleRadius F)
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
          (continuous_const.mul (hκc.comp continuous_fst))
          (fun p => mul_ne_zero two_ne_zero (hκne p.1))
        |>.add (((hκc.comp continuous_fst).mul
          ((continuous_snd.comp continuous_snd).pow 2)).div_const 2))))).mul
    ((hkt i).comp ((((continuous_fst.comp continuous_snd).sub
      ((hκc.comp continuous_fst).mul (continuous_snd.comp continuous_snd))).prodMk
      ((Real.continuous_cos.comp continuous_fst).prodMk
        (Real.continuous_sin.comp continuous_fst)))))).mul
    ((hkt j).comp ((((continuous_fst.comp continuous_snd).add
      ((hκc.comp continuous_fst).mul (continuous_snd.comp continuous_snd))).prodMk
      ((Real.continuous_cos.comp continuous_fst).prodMk
        (Real.continuous_sin.comp continuous_fst)))))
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
    have hkt : ∀ k : Fin 6,
        Continuous (fun v : ℝ => kernelTensorVec v (Real.cos θ) (Real.sin θ) k) := by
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
    have hkt : ∀ k : Fin 6,
        Continuous (fun v : ℝ => kernelTensorVec v (Real.cos θ) (Real.sin θ) k) := by
      intro k; fin_cases k <;> (unfold kernelTensorVec; dsimp only; fun_prop)
    have h1 : Continuous (fun p : ℝ × ℝ =>
        p.2 - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * p.1) := by fun_prop
    have h2 : Continuous (fun p : ℝ × ℝ =>
        p.2 + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * p.1) := by fun_prop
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
    have hkt : ∀ k : Fin 6,
        Continuous (fun v : ℝ => kernelTensorVec v (Real.cos θ) (Real.sin θ) k) := by
      intro k; fin_cases k <;> (unfold kernelTensorVec; dsimp only; fun_prop)
    have h1 : Continuous (fun p : ℝ × ℝ =>
        p.2 - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * p.1) := by fun_prop
    have h2 : Continuous (fun p : ℝ × ℝ =>
        p.2 + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * p.1) := by fun_prop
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
        (integrableOn_const (C := (1:ℝ)) measure_Ioo_lt_top.ne)
    simpa [mul_one] using h1.mul_prod (integrable_exp_neg_mul_sq ha)
  have hcont3 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos q.1.2) (Real.sin q.1.2))
        q.2 q.1.2 q.1.1 : ℂ) *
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
    ((integrableOn_const (C := (1:ℝ)) measure_Ioc_lt_top.ne).mul_prod
      ((integrable_exp_neg_mul_sq ha).const_mul M)).mul_prod
      (integrable_exp_neg_mul_sq hb).integrableOn
  have hcont3 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos q.1.1) (Real.sin q.1.1))
        q.1.2 q.1.1 q.2 : ℂ) *
        Complex.exp ((2 * π * q.2 *
          (q.1.2 * ν 0 + ν 1 * Real.cos q.1.1 + ν 2 * Real.sin q.1.1) : ℝ) * Complex.I)) :=
    (Complex.continuous_ofReal.comp
      ((continuous_cylKernelH_all hε i j hκmin (fun θ => (hbend θ).1)).comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))).mul (by fun_prop)
  have h3 : Integrable (fun q : (ℝ × ℝ) × ℝ =>
      (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos q.1.1) (Real.sin q.1.1))
        q.1.2 q.1.1 q.2 : ℂ) *
        Complex.exp ((2 * π * q.2 *
          (q.1.2 * ν 0 + ν 1 * Real.cos q.1.1 + ν 2 * Real.sin q.1.1) : ℝ) * Complex.I))
      (((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume).prod (volume.restrict S)) :=
    hdom3.mono' hcont3.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one,
        one_mul]
      exact hM i j (by linarith [(hbend q.1.1).1]) (by linarith [(hbend q.1.1).2])
        q.1.2 q.1.1 q.2)
  exact h3.integral_prod_left.integral_prod_left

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
  rw [← fourier_cutNormalKernel (w := fun μ => psiCut ε μ ^ 2) hF0 hκmin hS0 hbend
    (ScatCutKernelFourier3D.continuous_chiScale F)
    ((contDiff_psiCut hε).continuous.pow 2)
    (fun t => by rw [psiCut_even]) zero_le_one
    (fun t => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact ScatCutKernelFourier3D.psiCut_sq_le_one ε t)
    i j ν]
  -- Pull back `∫ Δ, cutNormalKernel Δ * Real.fourierChar ⟨Δ, ν⟩` via `e3ToProd` + `polarCoord`
  -- (exact same 20-line calculation as `fourier_cutNormalKernel`, followed by `cylKernelH_flip`
  -- to extend `r ∈ Ioi 0` to `r ∈ ℝ` with factor `1 / 2`).
  have hK_int := integrable_cutNormalKernel hF0 hκmin hS0 hbend
    (ScatCutKernelFourier3D.continuous_chiScale F)
    (show Continuous fun μ => psiCut ε μ ^ 2 from (contDiff_psiCut hε).continuous.pow 2) zero_le_one
    (fun t => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact ScatCutKernelFourier3D.psiCut_sq_le_one ε t)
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
  have hprod_int : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
        (fun μ => psiCut ε μ ^ 2) i j (e3ToProd.symm q) : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ (e3ToProd.symm q) ν) : ℂ)) :=
    volume_preserving_e3ToProd.symm.integrable_comp_of_integrable hfull_int
  have hpos : ∫ Δ : E3,
      ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
        (fun μ => psiCut ε μ ^ 2) i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ) =
      ∫ θ in Ioc (0 : ℝ) (2 * π), ∫ c : ℝ, ∫ r in Ioi (0 : ℝ),
        (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) c θ r : ℂ) *
          Complex.exp ((2 * π * r * (c * ν 0 + ν 1 * Real.cos θ + ν 2 * Real.sin θ) : ℝ) *
            Complex.I) := by
    have hstep1 : ∫ Δ : E3,
        ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
          (fun μ => psiCut ε μ ^ 2) i j Δ : ℝ) : ℂ) * (Real.fourierChar (inner ℝ Δ ν) : ℂ) =
        ∫ p : ℝ × ℝ, ∫ d₀ : ℝ,
          ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
            (fun μ => psiCut ε μ ^ 2) i j (e3ToProd.symm (d₀, p)) : ℝ) : ℂ) *
            (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, p)) ν) : ℂ) := by
      rw [← volume_preserving_e3ToProd.symm.integral_comp e3ToProd.symm.measurableEmbedding]
      exact integral_prod_symm _ hprod_int
    rw [hstep1, ← integral_comp_polarCoord_symm]
    have hpolar_eq : ∀ p ∈ polarCoord.target,
        p.1 • ∫ d₀ : ℝ,
          ((cutNormalKernel F a₁ a₂ b (chiScaleRadius F) (chiScale F)
              (fun μ => psiCut ε μ ^ 2) i j (e3ToProd.symm (d₀, polarCoord.symm p)) : ℝ) : ℂ) *
            (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, polarCoord.symm p)) ν) : ℂ) =
        ∫ c : ℝ,
          (cylKernelH F ε i j (bendForm a₁ a₂ b (Real.cos p.2) (Real.sin p.2)) c p.2 p.1 : ℂ) *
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
              (Real.fourierChar
                (inner ℝ (e3ToProd.symm (r * c, polarCoord.symm (r, θ))) ν) : ℂ) := by
        rw [hmul, smul_smul]; congr 1; field_simp [hr.ne']
      rw [hr_cancel, ← integral_smul]
      refine integral_congr_ae (.of_forall fun c => ?_)
      dsimp only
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
    rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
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
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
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
        (hg.intervalIntegral_add_eq 0 π)
    rw [hθ_shift _ (fun θ => by
      simp [Real.cos_add_two_pi, Real.sin_add_two_pi, bendForm, cylKernelH])]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    dsimp only
    conv_rhs => rw [← integral_Iic_eq_integral_Iio, ← neg_zero, ← integral_comp_neg_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    have hκ : bendForm a₁ a₂ b (Real.cos (θ + π)) (Real.sin (θ + π)) =
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) := by
      simp [bendForm, Real.cos_add_pi, Real.sin_add_pi]
    rw [hκ, ← cylKernelH_flip F ε i j _ c θ (-r), neg_neg]
    rw [Real.cos_add_pi, Real.sin_add_pi]
    congr 2; push_cast; ring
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
    rw [← integral_add (integrable_cylKernelH_outer_set hF0 hκmin hκle hε hbend i j ν (Ioi 0))
      (integrable_cylKernelH_outer_set hF0 hκmin hκle hε hbend i j ν (Iio 0))]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    rw [← integral_add (integrable_cylKernelH_Ioi_c hF0 hκmin hκle hε (hbend θ) i j ν)
      (integrable_cylKernelH_Iio_c hF0 hκmin hκle hε (hbend θ) i j ν)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    dsimp only
    have hu : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) =ᵐ[volume] (univ : Set ℝ) := by
      have : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
        ext x
        simp only [mem_union, mem_Ioi, mem_Iio, mem_compl_iff, mem_singleton_iff]
        exact ⟨fun h => h.elim (fun h => h.ne') (fun h => h.ne), fun h => (Ne.lt_or_gt h).symm⟩
      rw [this, ae_eq_univ, compl_compl]; exact measure_singleton 0
    rw [← setIntegral_union (Set.Ioi_disjoint_Iio_same) measurableSet_Iio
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

/-- `ContDiff ∞` is stable under `iteratedDeriv` (dot-notation helper). -/
lemma _root_.ContDiff.iteratedDeriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n g) := by
  rw [iteratedDeriv_eq_iterate]; exact hg.iterate_deriv n

lemma iteratedDeriv_add_right (a b : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv (a + b) f = iteratedDeriv a (iteratedDeriv b f) := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    Function.iterate_add]
  rfl

/-- Closed-form inductive bound on `iteratedDeriv m (k ↦ k⁻¹ ^ p * exp (β * k⁻¹))`
on `[κlo, κhi]`. -/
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
      refine ⟨(((contDiffAt_id.inv hκ0.ne').pow p).mul
          (Real.contDiff_exp.contDiffAt.comp κ
            (contDiffAt_const.mul (contDiffAt_id.inv hκ0.ne')))), ?_⟩
      simp only [iteratedDeriv_zero, abs_mul, abs_pow, abs_of_pos (inv_pos.2 hκ0),
        abs_of_pos (Real.exp_pos _), mul_zero, add_zero, pow_zero, one_mul, mul_one]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_pos.2 hκ0).le hinv p)
        (Real.exp_pos _).le⟩
  | m + 1, p => by
      obtain ⟨C₁, hC₁, ih₁⟩ := iteratedDeriv_inv_pow_exp m (p + 1)
      obtain ⟨C₂, hC₂, ih₂⟩ := iteratedDeriv_inv_pow_exp m (p + 2)
      refine ⟨((p : ℝ) + 1) * C₁ + C₂, by positivity, fun {κlo κhi} hlo hle β {κ} hκ => ?_⟩
      have hκ0 : 0 < κ := lt_of_lt_of_le hlo hκ.1
      have hcd_all : ContDiffAt ℝ ∞ (fun k : ℝ => k⁻¹ ^ p * rexp (β * k⁻¹)) κ :=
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
          exact (hasDerivAt_pow p (k⁻¹)).comp k hinv
        have hexp : HasDerivAt (fun t : ℝ => rexp (β * t⁻¹))
            (rexp (β * k⁻¹) * (β * (-(k ^ 2)⁻¹))) k :=
          (hinv.const_mul β).exp
        refine (hpow.mul hexp).congr_deriv ?_
        cases p with
        | zero => simp [pow_succ]; field_simp [hk.ne']
        | succ q => simp only [Nat.add_sub_cancel, pow_succ]; field_simp [hk.ne']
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
      refine ⟨hcd_all.of_le (by simp), ?_⟩
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, iteratedDeriv_fun_add hcd1 hcd2,
        iteratedDeriv_const_mul _ h1.1, iteratedDeriv_const_mul _ h2.1]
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
      rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul (f := fun k => rexp (-γ * k)) _
        (by fun_prop),
        iteratedDeriv_exp_neg_mul m γ κ]
      ring

private lemma iteratedDeriv_comp_affine : ∀ (m : ℕ) {g : ℝ → ℝ}, ContDiff ℝ ∞ g →
    ∀ (c s κ : ℝ),
      iteratedDeriv m (fun k => g (c + s * k)) κ = s ^ m * iteratedDeriv m g (c + s * κ)
  | 0, g, _, c, s, κ => by simp
  | m + 1, g, hg, c, s, κ => by
      have hd : deriv (fun k : ℝ => g (c + s * k)) = fun k => s * deriv g (c + s * k) := by
        ext k
        have h1 : HasDerivAt (fun t : ℝ => c + s * t) s k := by
          simpa using ((hasDerivAt_id k).const_mul s).const_add c
        have h2 : HasDerivAt g (deriv g (c + s * k)) (c + s * k) :=
          (hg.differentiable (by simp) (c + s * k)).hasDerivAt
        rw [mul_comm]; exact (h2.comp k h1).deriv
      have hdg : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
      have hcd : ContDiffAt ℝ m (fun k => deriv g (c + s * k)) κ :=
        (hdg.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffAt.of_le (by simp)
      rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul _ hcd,
        iteratedDeriv_comp_affine m hdg c s κ, ← iteratedDeriv_succ']
      ring

/-- Gaussian moments `∫_{-S}^{S} (a λ²)^m e^{a λ² u} dλ`; `gaussMom a S (m + 1)` is the
derivative of `gaussMom a S m`. -/
private noncomputable def gaussMom (a S : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  ∫ lam in (-S)..S, (a * lam ^ 2) ^ m * rexp (a * lam ^ 2 * u)

private lemma hasDerivAt_gaussMom (a S : ℝ) (m : ℕ) (u : ℝ) :
    HasDerivAt (gaussMom a S m) (gaussMom a S (m + 1) u) u := by
  have hcont : ∀ k : ℕ,
      Continuous (fun p : ℝ × ℝ => (a * p.2 ^ 2) ^ k * rexp (a * p.2 ^ 2 * p.1)) := by
    intro k; fun_prop
  have hsl : ∀ x : ℝ, Continuous fun t : ℝ => (x, t) :=
    fun x => continuous_const.prodMk continuous_id
  have hK : IsCompact (Metric.closedBall u 1 ×ˢ Set.uIcc (-S) S) :=
    (isCompact_closedBall u 1).prod isCompact_uIcc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hcont (m + 1)).continuousOn
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x lam => (a * lam ^ 2) ^ m * rexp (a * lam ^ 2 * x))
    (F' := fun x lam => (a * lam ^ 2) ^ (m + 1) * rexp (a * lam ^ 2 * x))
    (bound := fun _ => B) (a := -S) (b := S) (x₀ := u) (Metric.ball_mem_nhds u one_pos)
    (Filter.Eventually.of_forall fun x => ((hcont m).comp (hsl x)).aestronglyMeasurable)
    (((hcont m).comp (hsl u)).intervalIntegrable _ _)
    (((hcont (m + 1)).comp (hsl u)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ht x hx =>
      hB (x, t) ⟨Metric.ball_subset_closedBall hx, Set.uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ x _ => by
      have := (((hasDerivAt_id x).const_mul (a * t ^ 2)).exp).const_mul ((a * t ^ 2) ^ m)
      refine HasDerivAt.congr_deriv this ?_
      simp only [id]; ring)
  exact h.2

private lemma contDiff_gaussMom (a S : ℝ) : ∀ (n m : ℕ), ContDiff ℝ n (gaussMom a S m)
  | 0, m => contDiff_zero.2
      (continuous_iff_continuousAt.2 fun u => (hasDerivAt_gaussMom a S m u).continuousAt)
  | n + 1, m => by
      have hd : deriv (gaussMom a S m) = gaussMom a S (m + 1) :=
        funext fun u => (hasDerivAt_gaussMom a S m u).deriv
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun u => (hasDerivAt_gaussMom a S m u).differentiableAt, by simp, ?_⟩
      rw [hd]; exact contDiff_gaussMom a S n (m + 1)

/-- Smoothness and uniform derivative bounds of
`κ ↦ chiMoment F (chiScaleRadius F) (chiScale F) κ / κ` on `[κ_min / 4, 4 κ_max]` up to arbitrary
order `N : ℕ`. (`chiScale F` is constant, so `chiMoment` is a constant times `gaussMom`.) -/
lemma chiMoment_div_deriv_bound_N (N : ℕ) {F κ_min κ_max : ℝ} (_hF : 0 < F) (hκmin : 0 < κ_min)
    (_hκle : κ_min ≤ κ_max) :
    ContDiffOn ℝ N (fun κ => chiMoment F (chiScaleRadius F) (chiScale F) κ / κ) (Ioi 0) ∧
    ∃ Cχ > 0, ∀ m ≤ N, ∀ κ ∈ Icc (κ_min / 4) (4 * κ_max),
      |iteratedDeriv m (fun k => chiMoment F (chiScaleRadius F) (chiScale F) k / k) κ| ≤ Cχ := by
  have hfeq : (fun κ => chiMoment F (chiScaleRadius F) (chiScale F) κ / κ) =
      fun κ => (F ^ (1 / 4 : ℝ)) ^ 2 * gaussMom (F / 2) (chiScaleRadius F) 0 κ⁻¹ / κ := by
    funext κ
    unfold chiMoment gaussMom
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun lam _ => ?_
    simp only [chiScale, pow_zero, one_mul]
    congr 2; ring
  have hcd : ∀ κ : ℝ, 0 < κ → ContDiffAt ℝ N
      (fun κ => (F ^ (1 / 4 : ℝ)) ^ 2 * gaussMom (F / 2) (chiScaleRadius F) 0 κ⁻¹ / κ) κ :=
    fun κ hκ =>
      (contDiffAt_const.mul ((contDiff_gaussMom (F / 2) (chiScaleRadius F) N 0).contDiffAt.comp
        κ (contDiffAt_inv ℝ hκ.ne'))).div contDiffAt_id hκ.ne'
  have hcdOn : ContDiffOn ℝ N
      (fun κ => (F ^ (1 / 4 : ℝ)) ^ 2 * gaussMom (F / 2) (chiScaleRadius F) 0 κ⁻¹ / κ) (Ioi 0) :=
    fun κ hκ => (hcd κ hκ).contDiffWithinAt
  rw [hfeq]
  refine ⟨hcdOn, ?_⟩
  have hcont : ∀ m ≤ N, ContinuousOn (iteratedDeriv m
      (fun κ => (F ^ (1 / 4 : ℝ)) ^ 2 * gaussMom (F / 2) (chiScaleRadius F) 0 κ⁻¹ / κ))
      (Icc (κ_min / 4) (4 * κ_max)) := by
    intro m hm
    have h1 := hcdOn.continuousOn_iteratedDerivWithin (m := m) (by exact_mod_cast hm)
      isOpen_Ioi.uniqueDiffOn
    have h2 := h1.congr (fun x hx => (iteratedDerivWithin_of_isOpen isOpen_Ioi hx).symm)
    exact h2.mono fun x hx => lt_of_lt_of_le (by positivity) hx.1
  choose! C hC using fun m (hm : m ≤ N) => isCompact_Icc.exists_bound_of_continuousOn (hcont m hm)
  refine ⟨1 + ∑ j ∈ Finset.range (N + 1), |C j|, by positivity, fun m hm κ hκ => ?_⟩
  have h := hC m hm κ hκ
  rw [Real.norm_eq_abs] at h
  have hle : |C m| ≤ ∑ j ∈ Finset.range (N + 1), |C j| :=
    Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  linarith [le_abs_self (C m)]


/-- Bend linear functional `L_θ(a) = bendForm (a 0) (a 1) (a 2) (cos θ) (sin θ)`. -/
def bendLinCLM (θ : ℝ) : E3 →L[ℝ] ℝ :=
  (Real.cos θ ^ 2) • EuclideanSpace.proj (0 : Fin 3) +
  (Real.sin θ ^ 2) • EuclideanSpace.proj (1 : Fin 3) +
  (2 * Real.cos θ * Real.sin θ) • EuclideanSpace.proj (2 : Fin 3)

lemma bendLinCLM_apply (θ : ℝ) (a : E3) :
    bendLinCLM θ a = bendForm (a 0) (a 1) (a 2) (Real.cos θ) (Real.sin θ) := by
  simp only [bendLinCLM, bendForm, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]; ring

lemma opNorm_bendLinCLM_le (θ : ℝ) : ‖bendLinCLM θ‖ ≤ 4 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun a => ?_
  rw [bendLinCLM_apply, bendForm]
  have h0 : |a 0| ≤ ‖a‖ := by simpa using PiLp.norm_apply_le a (0 : Fin 3)
  have h1 : |a 1| ≤ ‖a‖ := by simpa using PiLp.norm_apply_le a (1 : Fin 3)
  have h2 : |a 2| ≤ ‖a‖ := by simpa using PiLp.norm_apply_le a (2 : Fin 3)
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
    _ ≤ |a 0 * Real.cos θ ^ 2| + |a 2 * (2 * Real.cos θ * Real.sin θ)| +
          |a 1 * Real.sin θ ^ 2| := by
        have := abs_add_le (a 0 * Real.cos θ ^ 2) (2 * a 2 * Real.cos θ * Real.sin θ)
        rw [show 2 * a 2 * Real.cos θ * Real.sin θ = a 2 * (2 * Real.cos θ * Real.sin θ)
          by ring] at this ⊢
        linarith
    _ = |a 0| * |Real.cos θ ^ 2| + |a 2| * |2 * Real.cos θ * Real.sin θ| +
          |a 1| * |Real.sin θ ^ 2| := by
        rw [abs_mul (a 0), abs_mul (a 2), abs_mul (a 1)]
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
  simp only [cutSymCLM, matUnitCLM, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  rw [Finset.sum_eq_single k]
  · simp [ScatCutKernelFourier3D.scatCutOpSym, mul_comm]
  · intro i _ hik; simp [Ne.symm hik]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

lemma opNorm_matUnitCLM_le (i j : Fin 6) : ‖matUnitCLM i j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  simp only [matUnitCLM, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
    norm_smul, PiLp.norm_single, norm_one, mul_one, one_mul]
  exact PiLp.norm_apply_le v j

private lemma contDiffAt_openNbhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} {n : WithTop ℕ∞} {m : ℕ}
    (h : ContDiffAt ℝ n f x) (hm : (m : WithTop ℕ∞) ≤ n) :
    ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ m f V := by
  obtain ⟨u, hu, hf⟩ := h.contDiffOn hm (by simp)
  obtain ⟨V, hVu, hVo, hxV⟩ := mem_nhds_iff.1 hu
  exact ⟨V, hVo, hxV, hf.mono hVu⟩

/-- Pointwise `C^n` gives continuity of the `m`-th derivative at the point, `m ≤ n`. -/
lemma _root_.ContDiffAt.continuousAt_iteratedDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ} {n : WithTop ℕ∞} {m : ℕ}
    (h : ContDiffAt ℝ n f x) (hm : (m : WithTop ℕ∞) ≤ n) :
    ContinuousAt (iteratedDeriv m f) x := by
  obtain ⟨V, hVo, hxV, hf⟩ := contDiffAt_openNbhd h hm
  have h1 := hf.continuousOn_iteratedDerivWithin (m := m) le_rfl hVo.uniqueDiffOn
  exact (h1.congr fun y hy => (iteratedDerivWithin_of_isOpen hVo hy).symm).continuousAt
    (hVo.mem_nhds hxV)

/-- Pointwise `C^n` gives differentiability of the `m`-th derivative at the point, `m + 1 ≤ n`. -/
lemma _root_.ContDiffAt.differentiableAt_iteratedDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ} {n : WithTop ℕ∞}
    {m : ℕ} (h : ContDiffAt ℝ n f x) (hm : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ n) :
    DifferentiableAt ℝ (iteratedDeriv m f) x := by
  obtain ⟨V, hVo, hxV, hf⟩ := contDiffAt_openNbhd h hm
  have h1 := hf.differentiableOn_iteratedDerivWithin (m := m) (by exact_mod_cast Nat.lt_succ_self m)
    hVo.uniqueDiffOn
  exact ((h1 x hxV).differentiableAt (hVo.mem_nhds hxV)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hVo.mem_nhds hxV) fun y hy =>
      (iteratedDerivWithin_of_isOpen hVo hy).symm)

/-- A `k`-th derivative along the first coordinate, as the iterated Fréchet derivative on `e₁`. -/
lemma iteratedDeriv_slice_fst {G : ℝ × ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ × ℝ)} (hS : IsOpen S)
    {n : WithTop ℕ∞} (hG : ContDiffOn ℝ n G S) {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ n)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ S) :
    iteratedDeriv k (fun t => G (t, q.2)) q.1 =
      iteratedFDeriv ℝ k G q (fun _ => ((1 : ℝ), ((0 : ℝ), (0 : ℝ)))) := by
  set a : ℝ × ℝ × ℝ := (0, q.2)
  set f' : ℝ × ℝ × ℝ → ℝ := fun v => G (v + a)
  set S' : Set (ℝ × ℝ × ℝ) := (fun v => v + a) ⁻¹' S
  have hS' : IsOpen S' := hS.preimage (continuous_id.add continuous_const)
  have hf' : ContDiffOn ℝ n f' S' :=
    hG.comp (contDiff_id.add contDiff_const).contDiffOn (fun v hv => hv)
  set g : ℝ →L[ℝ] ℝ × ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)
  have hgS : IsOpen (g ⁻¹' S') := hS'.preimage g.continuous
  have hq1 : g q.1 ∈ S' := by
    change g q.1 + a ∈ S
    convert hq using 1; ext <;> simp [g, a]
  have hfun : (fun t => G (t, q.2)) = f' ∘ g := by
    funext t; simp only [Function.comp_apply, f', g, a, ContinuousLinearMap.inl_apply]
    congr 1; ext <;> simp
  rw [hfun, iteratedDeriv_eq_iteratedFDeriv,
    ← iteratedFDerivWithin_of_isOpen _ hgS (show q.1 ∈ g ⁻¹' S' from hq1),
    g.iteratedFDerivWithin_comp_right hf' hS'.uniqueDiffOn hgS.uniqueDiffOn hq1 hk,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDerivWithin_of_isOpen _ hS' hq1]
  simp only [f']
  rw [iteratedFDeriv_comp_add_right]
  have : g q.1 + a = q := by ext <;> simp [g, a]
  rw [this]; rfl


end BendSymbolDerivs

end MathlibExt.Analysis.Scattering.ScatBendCylDeriv3D
