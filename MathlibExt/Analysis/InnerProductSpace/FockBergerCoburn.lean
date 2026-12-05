/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Preliminaries for the Berger–Coburn heat-flow problem on the Fock space

PARTIAL — skeleton; sections are filled in below.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn

open MeasureTheory Complex

/-! ### The objects of `BergerCoburnHeatFlowWanted` -/

/-- The Gaussian measure `dμ = (2π)^{-1} e^{-|z|²/2} dA` on `ℂ`. -/
noncomputable def fockMeasure : Measure ℂ :=
  volume.withDensity fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2))

/-- The normalized coherent state `k_a(z) = e^{z ā/2 - |a|²/4}`. -/
noncomputable def coherent (a z : ℂ) : ℂ := exp (z * (starRingEnd ℂ) a / 2 - ‖a‖ ^ 2 / 4)

/-- The finite combination `∑ cᵢ k_{aᵢ}` of coherent states. -/
noncomputable def combo {m : ℕ} (a c : Fin m → ℂ) (z : ℂ) : ℂ := ∑ i, c i * coherent (a i) z

/-- The `L²(dμ)` norm. -/
noncomputable def l2Norm (f : ℂ → ℂ) : ℝ := (∫ z, ‖f z‖ ^ 2 ∂fockMeasure) ^ (1 / 2 : ℝ)

/-- `T_g` is bounded on the span of the coherent states. -/
def ToeplitzBounded (g : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ (m m' : ℕ) (a c : Fin m → ℂ) (b d : Fin m' → ℂ),
    ‖∫ z, g z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖ ≤
      C * l2Norm (combo a c) * l2Norm (combo b d)

/-- The heat transform `H_{1/4} g(z) = π^{-1} ∫ g(w) e^{-|z-w|²} dA(w)`. -/
noncomputable def heatTransform (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.pi⁻¹ : ℂ) * ∫ w, g w * (Real.exp (-‖z - w‖ ^ 2) : ℂ)

/-! ### The density -/

/-- The Gaussian density of `fockMeasure` against Lebesgue measure. -/
noncomputable def fockDensity (z : ℂ) : ℝ := (2 * Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2)

theorem fockDensity_nonneg (z : ℂ) : 0 ≤ fockDensity z := by
  unfold fockDensity; positivity

theorem measurable_fockDensity : Measurable fockDensity := by
  unfold fockDensity; fun_prop

theorem fockMeasure_eq :
    fockMeasure = volume.withDensity fun z => ((fockDensity z).toNNReal : ENNReal) := rfl

/-- Integrals against `fockMeasure` are Lebesgue integrals against the density. -/
theorem integral_fockMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) : ∫ z, f z ∂fockMeasure = ∫ z, fockDensity z • f z := by
  rw [fockMeasure_eq, integral_withDensity_eq_integral_smul
    (measurable_fockDensity.real_toNNReal)]
  congr 1 with z
  rw [NNReal.smul_def, Real.coe_toNNReal _ (fockDensity_nonneg z)]

theorem integrable_fockMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} : Integrable f fockMeasure ↔ Integrable (fun z => fockDensity z • f z) := by
  rw [fockMeasure_eq, integrable_withDensity_iff_integrable_smul
    (measurable_fockDensity.real_toNNReal)]
  refine integrable_congr (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (fockDensity_nonneg z)]

/-! ### Gaussian identities for coherent states -/

/-- `|k_a(z)| e^{-|z|²/4} = e^{-|z-a|²/4}`. -/
theorem norm_coherent_mul_exp (a z : ℂ) :
    ‖coherent a z‖ * Real.exp (-‖z‖ ^ 2 / 4) = Real.exp (-‖z - a‖ ^ 2 / 4) := by
  rw [coherent, norm_exp, ← Real.exp_add]
  congr 1
  have h1 : (z * (starRingEnd ℂ) a / 2 - (‖a‖ : ℂ) ^ 2 / 4).re =
      (z * (starRingEnd ℂ) a).re / 2 - ‖a‖ ^ 2 / 4 := by
    simp [Complex.sub_re, ← Complex.ofReal_pow]
  have h2 : ‖z - a‖ ^ 2 = ‖z‖ ^ 2 + ‖a‖ ^ 2 - 2 * (z * (starRingEnd ℂ) a).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
  rw [h1, h2]; ring

/-- `|k_a(z)|² e^{-|z|²/2} = e^{-|z-a|²/2}`. -/
theorem norm_coherent_sq_mul_exp (a z : ℂ) :
    ‖coherent a z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / 2) = Real.exp (-‖z - a‖ ^ 2 / 2) := by
  have hsq : ∀ x : ℝ, Real.exp (-x / 2) = Real.exp (-x / 4) ^ 2 := fun x => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq, hsq, ← norm_coherent_mul_exp a z]; ring

/-! ### Gaussian integrals on `ℂ` -/

theorem integrable_exp_neg_mul_sq_norm_sub {c : ℝ} (hc : 0 < c) (a : ℂ) :
    Integrable (fun z : ℂ => Real.exp (-c * ‖z - a‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ)
    (b := (c : ℂ)) (by simpa using hc) 0 0).norm
  have h' : Integrable (fun z : ℂ => Real.exp (-c * ‖z‖ ^ 2)) := by
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [zero_mul, add_zero, norm_exp]
    congr 1
    simp [← Complex.ofReal_pow]
  exact h'.comp_sub_right a

theorem integral_exp_neg_mul_sq_norm_sub {c : ℝ} (hc : 0 < c) (a : ℂ) :
    ∫ z : ℂ, Real.exp (-c * ‖z - a‖ ^ 2) = Real.pi / c := by
  rw [integral_sub_right_eq_self (fun z : ℂ => Real.exp (-c * ‖z‖ ^ 2)) a,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hc, Complex.finrank_real_complex]
  norm_num

/-- `fockMeasure` is a probability measure. -/
theorem integral_fockDensity : ∫ z, fockDensity z = 1 := by
  have h := integral_exp_neg_mul_sq_norm_sub (c := 1 / 2) (by norm_num) 0
  simp only [sub_zero] at h
  unfold fockDensity
  rw [integral_const_mul]
  have : (fun z : ℂ => Real.exp (-‖z‖ ^ 2 / 2)) = fun z => Real.exp (-(1 / 2) * ‖z‖ ^ 2) := by
    ext z; congr 1; ring
  rw [this, h]
  field_simp

/-- `|k_a|² dμ` is the Gaussian `(2π)^{-1} e^{-|z-a|²/2} dA`. -/
theorem fockDensity_mul_norm_coherent_sq (a z : ℂ) :
    fockDensity z * ‖coherent a z‖ ^ 2 = fockDensity (z - a) := by
  unfold fockDensity
  rw [mul_assoc, mul_comm (Real.exp _), norm_coherent_sq_mul_exp]

theorem memLp_coherent (a : ℂ) : MemLp (coherent a) 2 fockMeasure := by
  have hm : Continuous (coherent a) := by unfold coherent; fun_prop
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ?_
  rw [integrable_fockMeasure_iff]
  simp only [smul_eq_mul, fockDensity_mul_norm_coherent_sq]
  unfold fockDensity
  refine ((integrable_exp_neg_mul_sq_norm_sub (c := 1 / 2) (by norm_num) a).const_mul
    (2 * Real.pi)⁻¹).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only; congr 2; ring

theorem integral_norm_coherent_sq (a : ℂ) : ∫ z, ‖coherent a z‖ ^ 2 ∂fockMeasure = 1 := by
  rw [integral_fockMeasure]
  simp only [smul_eq_mul, fockDensity_mul_norm_coherent_sq]
  rw [integral_sub_right_eq_self fockDensity a, integral_fockDensity]

/-- Coherent states are unit vectors of `L²(dμ)`. -/
theorem l2Norm_coherent (a : ℂ) : l2Norm (coherent a) = 1 := by
  rw [l2Norm, integral_norm_coherent_sq, Real.one_rpow]

theorem memLp_combo {m : ℕ} (a c : Fin m → ℂ) : MemLp (combo a c) 2 fockMeasure := by
  have : combo a c = ∑ i, fun z => c i * coherent (a i) z := by
    ext z; simp [combo]
  rw [this]
  exact memLp_finsetSum' _ fun i _ => (memLp_coherent (a i)).const_mul (c i)

end MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn
