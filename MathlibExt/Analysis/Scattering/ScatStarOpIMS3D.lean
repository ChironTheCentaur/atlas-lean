/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# `H¹` localization over a partition of unity (rung 4f, conversion C4, IMS)

For a partition `Σ_j φ_j² = 1` and a field `f` with (weak) derivatives `g_k`, the localized fields
`φ_j f` have derivatives `φ_j g_k + (∂_k φ_j) f`. Because `Σ_j φ_j ∂_k φ_j = ½ ∂_k Σ_j φ_j² = 0`,
the cross terms cancel EXACTLY:

  `Σ_j (‖φ_j f‖² + Σ_k ‖φ_j g_k + ∂_kφ_j f‖²) = ‖f‖² + Σ_k ‖g_k‖² + ‖f‖² Σ_j Σ_k (∂_kφ_j)²`.

So with `Σ_j Σ_k (∂_kφ_j)² ≤ Γ` (for rung 4a's boxes, `Γ = 3 · 64 · G²/R²`) the localized `H¹`
norms sum to at most `(1 + Γ)` times that of `f`. This is the outer bound `H-out` of the 4f
assembly (`ScatStarOpAssembly3D.star_op_assembly`), in derivative form.

The derivatives are passed as data (`g`, `dφ`): the statement is pointwise algebra plus one
integration, so it applies to classical and to weak derivatives alike. Identifying the weak
derivative of `φ_j f` as `φ_j g_k + ∂_kφ_j f` (product rule) and moving between this derivative
form and the Fourier-weighted `H¹` norm (Plancherel, conversion C1) are separate steps.

## Main results

* `ims_pointwise`: the exact identity at a point where `Σφ² = 1` and `Σφ ∂φ = 0`.
* `ims_pointwise_le`: the pointwise bound by `(1 + Γ)`, at every point (also off the support).
* `ims_integral_le`: the integrated bound `Σ_j ‖φ_j f‖²_{H¹} ≤ (1 + Γ) ‖f‖²_{H¹}`.

As far as we know nothing here is new; it is the IMS localization formula.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatStarOpIMS3D

open Finset MeasureTheory

variable {E F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- The pointwise `H¹` density `‖v‖² + Σ_k ‖w_k‖²` of a value `v` with derivative values `w_k`. -/
def h1Dens (v : F) (w : Fin n → F) : ℝ := ‖v‖ ^ 2 + ∑ k, ‖w k‖ ^ 2

omit [InnerProductSpace ℝ F] in
lemma h1Dens_nonneg (v : F) (w : Fin n → F) : 0 ≤ h1Dens v w := by
  unfold h1Dens
  exact add_nonneg (sq_nonneg _) (sum_nonneg fun k _ => sq_nonneg _)

lemma norm_smul_add_smul_sq (a b : ℝ) (v w : F) :
    ‖a • v + b • w‖ ^ 2 = a ^ 2 * ‖v‖ ^ 2 + 2 * (a * b) * inner ℝ v w + b ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
  simp only [Real.norm_eq_abs, conj_trivial]
  rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring

/-- **IMS identity, pointwise.** If `Σ_j φ_j² = 1` and `Σ_j φ_j ∂_kφ_j = 0` for every `k`, the
localized `H¹` densities sum to that of `f` plus `‖f‖² Σ_j Σ_k (∂_kφ_j)²`. -/
theorem ims_pointwise (s : Finset ι) (φ : ι → ℝ) (dφ : ι → Fin n → ℝ) (v : F) (w : Fin n → F)
    (hpou : ∑ j ∈ s, φ j ^ 2 = 1) (hcross : ∀ k, ∑ j ∈ s, φ j * dφ j k = 0) :
    ∑ j ∈ s, h1Dens (φ j • v) (fun k => φ j • w k + dφ j k • v) =
      h1Dens v w + ‖v‖ ^ 2 * ∑ j ∈ s, ∑ k, dφ j k ^ 2 := by
  unfold h1Dens
  simp only [norm_smul_add_smul_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [sum_add_distrib, ← sum_mul, hpou, one_mul, sum_comm]
  have : ∀ k, ∑ j ∈ s, (φ j ^ 2 * ‖w k‖ ^ 2 + 2 * (φ j * dφ j k) * inner ℝ (w k) v +
      dφ j k ^ 2 * ‖v‖ ^ 2) = ‖w k‖ ^ 2 + ‖v‖ ^ 2 * ∑ j ∈ s, dφ j k ^ 2 := by
    intro k
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hpou, ← sum_mul, ← sum_mul, ← mul_sum,
      hcross k]
    ring
  simp only [this, sum_add_distrib, ← mul_sum]
  rw [sum_comm (s := s)]
  ring

/-- **IMS bound, pointwise.** At every point, if either `v = 0` and `w = 0`, or the partition
conditions hold, and `Σ_j Σ_k (∂_kφ_j)² ≤ Γ`, the localized densities sum to at most
`(1 + Γ)` times that of `f`. -/
theorem ims_pointwise_le (s : Finset ι) (φ : ι → ℝ) (dφ : ι → Fin n → ℝ) (v : F)
    (w : Fin n → F) {Γ : ℝ} (hΓ0 : 0 ≤ Γ) (hΓ : ∑ j ∈ s, ∑ k, dφ j k ^ 2 ≤ Γ)
    (hpart : (v = 0 ∧ ∀ k, w k = 0) ∨
      (∑ j ∈ s, φ j ^ 2 = 1 ∧ ∀ k, ∑ j ∈ s, φ j * dφ j k = 0)) :
    ∑ j ∈ s, h1Dens (φ j • v) (fun k => φ j • w k + dφ j k • v) ≤ (1 + Γ) * h1Dens v w := by
  rcases hpart with ⟨hv, hw⟩ | ⟨hpou, hcross⟩
  · subst hv
    simp only [hw, smul_zero, add_zero, h1Dens, norm_zero]
    simp
  · rw [ims_pointwise s φ dφ v w hpou hcross]
    have h1 : ‖v‖ ^ 2 * ∑ j ∈ s, ∑ k, dφ j k ^ 2 ≤ ‖v‖ ^ 2 * Γ :=
      mul_le_mul_of_nonneg_left hΓ (sq_nonneg _)
    have h2 : ‖v‖ ^ 2 ≤ h1Dens v w := by
      unfold h1Dens; have : 0 ≤ ∑ k, ‖w k‖ ^ 2 := sum_nonneg fun k _ => sq_nonneg _
      linarith
    nlinarith [h1Dens_nonneg v w]

variable [MeasurableSpace E] {μ : Measure E}

/-- **IMS bound, integrated (`H-out` of the 4f assembly).** For `f` with derivative fields
`g_k`, a finite partition `φ_j` with derivatives `dφ_j k`, and the partition conditions at every
point where `f` or some `g_k` is nonzero:
`Σ_j ∫ h1Dens(φ_j f, φ_j g + ∂φ_j f) ≤ (1 + Γ) ∫ h1Dens(f, g)`. -/
theorem ims_integral_le (s : Finset ι) (φ : ι → E → ℝ) (dφ : ι → Fin n → E → ℝ) (f : E → F)
    (g : Fin n → E → F) {Γ : ℝ} (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ x, ∑ j ∈ s, ∑ k, dφ j k x ^ 2 ≤ Γ)
    (hpart : ∀ x, (f x = 0 ∧ ∀ k, g k x = 0) ∨
      (∑ j ∈ s, φ j x ^ 2 = 1 ∧ ∀ k, ∑ j ∈ s, φ j x * dφ j k x = 0))
    (hint : ∀ j ∈ s, Integrable
      (fun x => h1Dens (φ j x • f x) (fun k => φ j x • g k x + dφ j k x • f x)) μ)
    (hintf : Integrable (fun x => h1Dens (f x) (fun k => g k x)) μ) :
    ∑ j ∈ s, ∫ x, h1Dens (φ j x • f x) (fun k => φ j x • g k x + dφ j k x • f x) ∂μ ≤
      (1 + Γ) * ∫ x, h1Dens (f x) (fun k => g k x) ∂μ := by
  rw [← integral_finsetSum s hint, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum s hint) (hintf.const_mul _) fun x => ?_
  exact ims_pointwise_le s (fun j => φ j x) (fun j k => dφ j k x) (f x) (fun k => g k x) hΓ0
    (hΓ x) (hpart x)

end MathlibExt.Analysis.Scattering.ScatStarOpIMS3D
