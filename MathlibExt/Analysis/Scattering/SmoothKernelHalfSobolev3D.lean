/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D

/-!
# `C¹` kernels with integrable profiles are bounded in `H^{-1/2}` (BR-11g-4b)

`OffDiagonalSchurL2Global3D` (#1550) proves `|Re⟨R f, f⟩| ≲ ‖f‖²_{H^{-1/2}}` for kernels
`c(x, y) |x - y|⁻²` supported in `|x - y| < D`. This file does the same for kernels that are
`C¹` in `x` everywhere, diagonal included, but need not have compact support: only integrable
profiles are asked for. Gaussian tails, which never vanish, are the intended use.

## Main results

* `SmoothKernel G G' k k₁`: `G` measurable, `HasFDerivAt (G · y) (G' x y) x` for all `x, y`,
  `|G(x, y)| ≤ k(x - y)`, `‖G'(x, y)‖ ≤ k₁(x - y)`, `k` and `k₁` integrable.
* `SmoothKernel.integral_mul_lineDeriv`, `inner_op_lineDeriv`, `weak_bound`: integration by parts
  in `x` (Mathlib's `integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable`), so
  `‖⟨∂ᵥψ, R u⟩‖ ≤ (∫ k₁) ‖v‖ ‖u‖ ‖ψ‖` for Schwartz `ψ`; `norm_op_le`: `‖R u‖ ≤ (∫ k) ‖u‖`
  (#1550's `SchurKernel`).
* `SmoothKernel.symm`, `inner_symm_op_self`: the symmetric part `(G(x, y) + G(y, x)) / 2` has the
  mean profiles, and its form is `Re⟨R u, u⟩`.
* `SmoothKernel.abs_re_inner_le` (headline): if `G(x, y)` and `G(y, x)` are both `SmoothKernel`s,
  `|Re⟨R f, f⟩| ≤ √(λ K₀² + 3 K₁² / 4) ∫ |𝓕 f|² / √(λ + π²|ξ|²)` for Schwartz `f`, with
  `K₀`, `K₁` the means of the profile integrals. This is `norm_inner_le_halfSobolev_of_weak`
  (#1548) applied to the symmetric part.

## Scope

* No singular kernels: `G` must be differentiable on the diagonal. Kernels like `|x - y|⁻²` go
  through #1550's `OffDiagAmplitude` instead.
* Constants are not sharp. The mathematics is classical (Schur test, integration by parts); no
  novelty is claimed.

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton University
  Press 1995, Chapter 0.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SmoothKernelHalfSobolev3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
open MeasureTheory Real SchwartzMap LineDeriv Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate

local notation "L2" => Lp (α := E3) ℂ 2

/-- A real kernel `G(x, y)`, differentiable in `x` everywhere (no exception on the diagonal), with
`|G(x, y)| ≤ k(x - y)` and `‖∂ₓ G(x, y)‖ ≤ k₁(x - y)` for integrable profiles `k`, `k₁`. -/
structure SmoothKernel (G : E3 → E3 → ℝ) (G' : E3 → E3 → (E3 →L[ℝ] ℝ)) (k k₁ : E3 → ℝ) :
    Prop where
  meas : Measurable fun p : E3 × E3 => G p.1 p.2
  meas' : ∀ v, Measurable fun p : E3 × E3 => G' p.1 p.2 v
  deriv : ∀ x y, HasFDerivAt (fun x => G x y) (G' x y) x
  int : Integrable k
  int₁ : Integrable k₁
  le : ∀ x y, |G x y| ≤ k (x - y)
  le' : ∀ x y, ‖G' x y‖ ≤ k₁ (x - y)

namespace SmoothKernel

variable {G : E3 → E3 → ℝ} {G' : E3 → E3 → (E3 →L[ℝ] ℝ)} {k k₁ : E3 → ℝ}

theorem schur (h : SmoothKernel G G' k k₁) : SchurKernel G k := ⟨h.meas, h.int, h.le⟩

theorem schur_deriv (h : SmoothKernel G G' k k₁) (v : E3) :
    SchurKernel (fun x y => G' x y v) (fun z => ‖v‖ * k₁ z) where
  meas := h.meas' v
  int := h.int₁.const_mul _
  le x y := by
    rw [mul_comm]
    exact (Real.norm_eq_abs _ ▸ (G' x y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (h.le' x y) (norm_nonneg _))

/-- The operator with kernel `G` on `L²(ℝ³; ℂ)`. -/
def op (h : SmoothKernel G G' k k₁) : L2 →L[ℂ] L2 := h.schur.op

/-- The operator with kernel `∂ₓ G(x, y) · v`. -/
def derivOp (h : SmoothKernel G G' k k₁) (v : E3) : L2 →L[ℂ] L2 := (h.schur_deriv v).op

theorem norm_op_le (h : SmoothKernel G G' k k₁) (u : L2) : ‖h.op u‖ ≤ (∫ z, k z) * ‖u‖ :=
  h.schur.norm_op_le u

theorem norm_derivOp_le (h : SmoothKernel G G' k k₁) (v : E3) (u : L2) :
    ‖h.derivOp v u‖ ≤ (∫ z, k₁ z) * ‖v‖ * ‖u‖ := by
  refine ((h.schur_deriv v).norm_op_le u).trans_eq ?_
  rw [integral_const_mul]; ring

theorem inner_op_eq {G : E3 → E3 → ℝ} {k : E3 → ℝ} (hG : SchurKernel G k) (u : L2)
    (χ : 𝓢(E3, ℂ)) : ⟪hG.op u, χ.toLp 2⟫ = ∫ y, conj (u y) * ∫ x, (G x y : ℂ) * χ x := by
  have e : formFun G u (χ.toLp 2) =ᵐ[volume.prod volume] formFun G u χ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (χ.coeFn_toLp 2 volume)] with p hp
    simp only [formFun, hp]
  rw [hG.inner_op, integral_congr_ae e,
    integral_prod_symm _ ((hG.form_bound u (χ.toLp 2)).1.congr e)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [formFun]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

/-- Integration by parts in `x` for fixed `y`, against a Schwartz function. -/
theorem integral_mul_lineDeriv (h : SmoothKernel G G' k k₁) (v y : E3) (ψ : 𝓢(E3, ℂ)) :
    ∫ x, (G x y : ℂ) * (∂_{v} ψ : 𝓢(E3, ℂ)) x = - ∫ x, (G' x y v : ℂ) * ψ x := by
  have hb : ∀ (φ : 𝓢(E3, ℂ)) x, ‖φ x‖ ≤ ‖φ.toBoundedContinuousFunction‖ := fun φ x =>
    φ.toBoundedContinuousFunction.norm_coe_le_norm x
  have hk : Integrable fun x => k (x - y) := h.int.comp_sub_right y
  have hk₁ : Integrable fun x => ‖v‖ * k₁ (x - y) := (h.int₁.comp_sub_right y).const_mul _
  have hGm : Measurable fun x => G x y := h.meas.comp (measurable_id.prodMk measurable_const)
  have hG'm : Measurable fun x => G' x y v :=
    (h.meas' v).comp (measurable_id.prodMk measurable_const)
  have int1 : ∀ φ : 𝓢(E3, ℂ), Integrable fun x => (G x y : ℂ) * φ x := fun φ => by
    refine (hk.mul_const ‖φ.toBoundedContinuousFunction‖).mono'
      ((Complex.measurable_ofReal.comp hGm).aestronglyMeasurable.mul
        φ.continuous.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (h.le x y) (hb φ x) (norm_nonneg _) ((abs_nonneg _).trans (h.le x y))
  have int2 : Integrable fun x => (G' x y v : ℂ) * ψ x := by
    refine (hk₁.mul_const ‖ψ.toBoundedContinuousFunction‖).mono'
      ((Complex.measurable_ofReal.comp hG'm).aestronglyMeasurable.mul
        ψ.continuous.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ((h.schur_deriv v).le x y) (hb ψ x) (norm_nonneg _)
      ((abs_nonneg _).trans ((h.schur_deriv v).le x y))
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℂ) (v := v)
    (f := fun x => (G x y : ℂ)) (f' := fun x => (G' x y v : ℂ))
    (g := fun x => ψ x) (g' := fun x => (∂_{v} ψ : 𝓢(E3, ℂ)) x) int2 (int1 _) (int1 ψ)
    (fun x _ => ((h.deriv x y).hasLineDerivAt v).ofReal_comp)
    (fun x _ => by
      rw [SchwartzMap.lineDerivOp_apply]
      exact (ψ.differentiable x).lineDifferentiableAt.hasLineDerivAt)
  simpa using key

/-- **Weak derivative of `R u`**: `⟨R u, ∂ᵥ ψ⟩ = -⟨Dᵥ u, ψ⟩` for every Schwartz `ψ`. -/
theorem inner_op_lineDeriv (h : SmoothKernel G G' k k₁) (v : E3) (u : L2) (ψ : 𝓢(E3, ℂ)) :
    ⟪h.op u, (∂_{v} ψ).toLp 2⟫ = -⟪h.derivOp v u, ψ.toLp 2⟫ := by
  rw [op, derivOp, inner_op_eq, inner_op_eq, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [h.integral_mul_lineDeriv v y ψ]; ring

/-- **Weak `H¹` bound**, in the form asked for by `norm_inner_le_halfSobolev_of_weak`. -/
theorem weak_bound (h : SmoothKernel G G' k k₁) (v : E3) (u : L2) (ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{v} ψ).toLp 2, h.op u⟫‖ ≤ (∫ z, k₁ z) * ‖v‖ * ‖u‖ * ‖ψ.toLp 2‖ := by
  rw [norm_inner_symm, h.inner_op_lineDeriv, norm_neg]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (h.norm_derivOp_le v u) (norm_nonneg _))

variable {G₂' : E3 → E3 → (E3 →L[ℝ] ℝ)} {k₂ k₃ : E3 → ℝ}

/-- The transposed kernel gives the adjoint. -/
theorem inner_op_transpose (h : SmoothKernel G G' k k₁)
    (h₂ : SmoothKernel (fun x y => G y x) G₂' k₂ k₃) (u w : L2) :
    ⟪h.op u, w⟫ = ⟪u, h₂.op w⟫ := by
  rw [← inner_conj_symm u, op, op, SchurKernel.inner_op, SchurKernel.inner_op, ← integral_conj,
    ← integral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [formFun, Prod.fst_swap, Prod.snd_swap, map_mul, Complex.conj_ofReal,
    Complex.conj_conj]
  ring

/-- The symmetric part `(G(x, y) + G(y, x)) / 2` of the kernel. -/
theorem symm (h : SmoothKernel G G' k k₁) (h₂ : SmoothKernel (fun x y => G y x) G₂' k₂ k₃) :
    SmoothKernel (fun x y => (G x y + G y x) / 2) (fun x y => (2⁻¹ : ℝ) • (G' x y + G₂' x y))
      (fun z => (k z + k₂ z) / 2) (fun z => (k₁ z + k₃ z) / 2) where
  meas := (h.meas.add h₂.meas).div_const 2
  meas' v := ((h.meas' v).add (h₂.meas' v)).const_mul (2⁻¹ : ℝ)
  deriv x y := by
    have := ((h.deriv x y).add (h₂.deriv x y)).const_smul (2⁻¹ : ℝ)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [div_eq_inv_mul]
  int := (h.int.add h₂.int).div_const 2
  int₁ := (h.int₁.add h₂.int₁).div_const 2
  le x y := by
    have h1 := h.le x y
    have h2 := h₂.le x y
    rw [abs_div, abs_two, div_le_div_iff_of_pos_right two_pos]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  le' x y := by
    rw [norm_smul, norm_inv, Real.norm_ofNat, inv_mul_eq_div,
      div_le_div_iff_of_pos_right two_pos]
    exact (norm_add_le _ _).trans (add_le_add (h.le' x y) (h₂.le' x y))

theorem inner_symm_op (h : SmoothKernel G G' k k₁)
    (h₂ : SmoothKernel (fun x y => G y x) G₂' k₂ k₃) (u w : L2) :
    ⟪(h.symm h₂).op u, w⟫ = (⟪h.op u, w⟫ + ⟪h₂.op u, w⟫) / 2 := by
  rw [op, op, op, SchurKernel.inner_op, SchurKernel.inner_op, SchurKernel.inner_op,
    ← integral_add (h.schur.form_bound u w).1 (h₂.schur.form_bound u w).1, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [formFun]
  push_cast; ring

theorem symm_op_symmetric (h : SmoothKernel G G' k k₁)
    (h₂ : SmoothKernel (fun x y => G y x) G₂' k₂ k₃) (u w : L2) :
    ⟪(h.symm h₂).op u, w⟫ = ⟪u, (h.symm h₂).op w⟫ := by
  have hc : ⟪h₂.op u, w⟫ = ⟪u, h.op w⟫ := by
    rw [← inner_conj_symm, ← h.inner_op_transpose h₂, inner_conj_symm]
  rw [h.inner_symm_op h₂, ← inner_conj_symm u, h.inner_symm_op h₂, h.inner_op_transpose h₂, hc,
    map_div₀, map_add, inner_conj_symm, inner_conj_symm, map_ofNat, add_comm]

theorem inner_symm_op_self (h : SmoothKernel G G' k k₁)
    (h₂ : SmoothKernel (fun x y => G y x) G₂' k₂ k₃) (u : L2) :
    ⟪(h.symm h₂).op u, u⟫ = ((⟪h.op u, u⟫).re : ℂ) := by
  have h1 : ⟪h₂.op u, u⟫ = conj ⟪h.op u, u⟫ := by
    rw [h.inner_op_transpose h₂, inner_conj_symm]
  rw [h.inner_symm_op h₂, h1, Complex.add_conj]
  push_cast; ring

/-- `norm_inner_le_halfSobolev_of_weak` for the operator of a symmetric kernel. -/
theorem norm_inner_le (h : SmoothKernel G G' k k₁) {lam : ℝ} (hlam : 0 < lam)
    (hsym : ∀ u w, ⟪h.op u, w⟫ = ⟪u, h.op w⟫) (f : 𝓢(E3, ℂ)) :
    ‖⟪h.op (f.toLp 2), f.toLp 2⟫‖ ≤
      √(lam * (∫ z, k z) ^ 2 + 3 * (∫ z, k₁ z) ^ 2 / 4) *
        ∫ ξ, ‖FourierTransform.fourier (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  have hk₁ : 0 ≤ ∫ z, k₁ z :=
    integral_nonneg fun z => (norm_nonneg _).trans (by simpa using h.le' z 0)
  exact norm_inner_le_halfSobolev_of_weak hlam h.op.toLinearMap hsym hk₁ h.norm_op_le
    (fun j u ψ => by simpa [ej] using h.weak_bound (ej j) u ψ) f

/-- **Headline.** If `G(x, y)` and `G(y, x)` are both `SmoothKernel`s, the operator `R` with kernel
`G` satisfies, for Schwartz `f`,
`|Re⟨R f, f⟩| ≤ √(λ K₀² + 3 K₁² / 4) ∫ |𝓕 f|² / √(λ + π²|ξ|²)`, where `K₀ = (∫ k + ∫ k₂) / 2` and
`K₁ = (∫ k₁ + ∫ k₃) / 2` are the means of the profile integrals. -/
theorem abs_re_inner_le (h : SmoothKernel G G' k k₁)
    (h₂ : SmoothKernel (fun x y => G y x) G₂' k₂ k₃) {lam : ℝ} (hlam : 0 < lam)
    (f : 𝓢(E3, ℂ)) :
    |(⟪h.op (f.toLp 2), f.toLp 2⟫).re| ≤
      √(lam * (((∫ z, k z) + ∫ z, k₂ z) / 2) ^ 2 + 3 * (((∫ z, k₁ z) + ∫ z, k₃ z) / 2) ^ 2 / 4) *
        ∫ ξ, ‖FourierTransform.fourier (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  have key := (h.symm h₂).norm_inner_le hlam (h.symm_op_symmetric h₂) f
  rw [h.inner_symm_op_self h₂, Complex.norm_real, Real.norm_eq_abs] at key
  rwa [integral_div, integral_div, integral_add h.int h₂.int,
    integral_add h.int₁ h₂.int₁] at key

end SmoothKernel

end MathlibExt.Analysis.Scattering.SmoothKernelHalfSobolev3D
