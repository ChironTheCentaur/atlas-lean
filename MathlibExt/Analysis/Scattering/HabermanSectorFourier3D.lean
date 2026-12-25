/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemma33Strichartz3D
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Haberman's sector bound, rung SP1: Fourier-support separation for triple products

`integral_fourierInv_triple_eq_zero`: if `a η ≠ 0` and `b ζ ≠ 0` force `H (ζ − η) = 0`, then
`∫ 𝓕⁻H · 𝓕⁻a · conj 𝓕⁻b = 0`. Route: `𝓕⁻H · 𝓕⁻a = 𝓕⁻(H ⋆ a)`, `H ⋆ a ∈ L¹ ∩ L^∞ ⊂ L²`, Parseval
for integrable `L²` functions (`integral_conj_fourier_mul`, via the `L²` Fourier isometry), and
`H ⋆ a` vanishes on the support of `b`. Plan: `haberman-mag-stab-3d/ms2/sector/HANDOFF_SECTOR.md`.
-/

@[expose] public noncomputable section
open MeasureTheory FourierTransform
open scoped ENNReal ComplexConjugate

namespace MathlibExt.Analysis.Scattering.HabermanSectorFourier3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- An integrable function bounded by `K` is in `L²`. -/
theorem memLp_two_of_integrable_bdd {c : R3 → ℂ} (hc : Integrable c) {K : ℝ}
    (hK : ∀ x, ‖c x‖ ≤ K) : MemLp c 2 := by
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
  refine (hc.norm.const_mul K).mono' (hc.aestronglyMeasurable.norm.pow 2) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  have h0 := norm_nonneg (c x)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right (hK x) h0

/-- **Parseval** for integrable `L²` functions: `∫ conj (𝓕 f) · 𝓕 g = ∫ conj f · g`. -/
theorem integral_conj_fourier_mul {f g : R3 → ℂ} (hf : Integrable f) (hf2 : MemLp f 2)
    (hg : Integrable g) (hg2 : MemLp g 2) :
    ∫ x, conj (𝓕 f x) * 𝓕 g x = ∫ x, conj (f x) * g x := by
  have key := Lp.inner_fourier_eq (hf2.toLp f) (hg2.toLp g)
  rw [L2.inner_def, L2.inner_def] at key
  have e1 := fourier_ae_eq_toLp_fourier hf hf2
  have e2 := fourier_ae_eq_toLp_fourier hg hg2
  calc ∫ x, conj (𝓕 f x) * 𝓕 g x
      = ∫ x, inner ℂ ((𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure R3)) x)
          ((𝓕 (hg2.toLp g) : Lp ℂ 2 (volume : Measure R3)) x) := by
        refine integral_congr_ae ?_
        filter_upwards [e1, e2] with x h1 h2
        rw [← h1, ← h2]; simp [mul_comm]
    _ = ∫ x, inner ℂ ((hf2.toLp f) x) ((hg2.toLp g) x) := key
    _ = ∫ x, conj (f x) * g x := by
        refine integral_congr_ae ?_
        filter_upwards [hf2.coeFn_toLp, hg2.coeFn_toLp] with x h1 h2
        rw [h1, h2]; simp [mul_comm]

/-- **SP1: Fourier-support separation.** If `a η ≠ 0` and `b ζ ≠ 0` force `H (ζ − η) = 0`, then
`∫ 𝓕⁻H · 𝓕⁻a · conj 𝓕⁻b = 0` (`H, a` integrable, `a` bounded, `b` integrable and `L²`). -/
theorem integral_fourierInv_triple_eq_zero {H a b : R3 → ℂ} (hH : Integrable H)
    (ha : Integrable a) {K : ℝ} (haK : ∀ ξ, ‖a ξ‖ ≤ K) (hb : Integrable b) (hb2 : MemLp b 2)
    (hsep : ∀ η ζ, a η ≠ 0 → b ζ ≠ 0 → H (ζ - η) = 0) :
    ∫ x, 𝓕⁻ H x * 𝓕⁻ a x * conj (𝓕⁻ b x) = 0 := by
  set c : R3 → ℂ := convolution H a (ContinuousLinearMap.mul ℂ ℂ) volume with hcdef
  have hc : Integrable c := hH.integrable_convolution _ ha
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (haK 0)
  have hcK : ∀ ζ, ‖c ζ‖ ≤ (∫ t, ‖H t‖) * K := by
    intro ζ
    calc ‖c ζ‖ = ‖∫ t, H t * a (ζ - t)‖ := rfl
      _ ≤ ∫ t, ‖H t * a (ζ - t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, ‖H t‖ * K := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (hH.norm.mul_const K) (Filter.Eventually.of_forall fun t => ?_)
          simp only [norm_mul]; exact mul_le_mul_of_nonneg_left (haK _) (norm_nonneg _)
      _ = (∫ t, ‖H t‖) * K := integral_mul_const _ _
  have hc2 : MemLp c 2 := memLp_two_of_integrable_bdd hc hcK
  -- the product of the inverse transforms is the inverse transform of the convolution
  have hprod : ∀ x, 𝓕⁻ H x * 𝓕⁻ a x = 𝓕 c (-x) := by
    intro x
    rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
    exact (Real.fourier_mul_convolution_eq hH ha (-x)).symm
  -- the convolution vanishes on the support of `b`
  have hcb : ∀ ζ, conj (b ζ) * c ζ = 0 := by
    intro ζ
    by_cases hbz : b ζ = 0
    · simp [hbz]
    · have : c ζ = 0 := by
        change ∫ t, H t * a (ζ - t) = 0
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => ?_)
        by_cases hat : a (ζ - t) = 0
        · simp [hat]
        · have := hsep (ζ - t) ζ hat hbz
          simp only [sub_sub_cancel] at this
          simp [this]
      simp [this]
  calc ∫ x, 𝓕⁻ H x * 𝓕⁻ a x * conj (𝓕⁻ b x)
      = ∫ x, conj (𝓕 b (-x)) * 𝓕 c (-x) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        beta_reduce; rw [hprod x, Real.fourierInv_eq_fourier_neg b x]; ring
    _ = ∫ x, conj (𝓕 b x) * 𝓕 c x := integral_neg_eq_self (fun x => conj (𝓕 b x) * 𝓕 c x) volume
    _ = ∫ x, conj (b x) * c x := integral_conj_fourier_mul hb hb2 hc hc2
    _ = 0 := by simp [hcb]

end MathlibExt.Analysis.Scattering.HabermanSectorFourier3D

