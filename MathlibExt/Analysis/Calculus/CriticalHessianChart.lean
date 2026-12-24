/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The Hessian at a critical point does not depend on the chart (BR3, rung T2s-a)

Yi's condition (ii) (arXiv 2612.02842, Theorem 1) is stated with the boundary Hessian
`Hess_Σ R(x, y, ·)` at a critical point `p` of `R|_Σ`. In Lean the Hessian is taken in a chart
`φ` of `Σ` (`MetricFocusDichotomy3D.chartHess`). This file shows that at a critical point the choice
of chart does not matter: for a reparametrization `φ ∘ τ`,

`D²(g ∘ τ)(x)(v, v) = D²g(τ x)(Dτ(x) v, Dτ(x) v)` whenever `Dg(τ x) = 0`

(`fderiv_fderiv_comp_of_critical`; with `g = f ∘ φ`, `hessian_reparam_of_critical`). The
second-order term `Dg(τ x)(D²τ(x)(v, v))` of the chain rule is the one killed by criticality.
Mathlib-only.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Calculus.CriticalHessian

open Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Second derivative of a composition at a critical point.** If `g` is `C²` at `τ x`, `τ` is
`C²` at `x` and `Dg(τ x) = 0`, then `D²(g ∘ τ)(x)(v, w) = D²g(τ x)(Dτ(x) v, Dτ(x) w)`. -/
theorem fderiv_fderiv_comp_of_critical {g : E → ℝ} {τ : F → E} {x : F}
    (hg : ContDiffAt ℝ 2 g (τ x)) (hτ : ContDiffAt ℝ 2 τ x) (hcrit : fderiv ℝ g (τ x) = 0)
    (v w : F) :
    fderiv ℝ (fderiv ℝ (g ∘ τ)) x v w =
      fderiv ℝ (fderiv ℝ g) (τ x) (fderiv ℝ τ x v) (fderiv ℝ τ x w) := by
  -- `D(g ∘ τ) y = Dg(τ y) ∘ Dτ(y)` near `x`
  have hgev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g (τ y) := by
    have h1 : ∀ᶠ z in 𝓝 (τ x), DifferentiableAt ℝ g z :=
      (hg.eventually (by simp)).mono fun z (hz : ContDiffAt ℝ 2 g z) =>
        hz.differentiableAt (by norm_num)
    exact hτ.continuousAt.eventually h1
  have hτev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ τ y :=
    (hτ.eventually (by simp)).mono fun y (hy : ContDiffAt ℝ 2 τ y) =>
      hy.differentiableAt (by norm_num)
  have heq : fderiv ℝ (g ∘ τ) =ᶠ[𝓝 x] fun y => (fderiv ℝ g (τ y)).comp (fderiv ℝ τ y) := by
    filter_upwards [hgev, hτev] with y h1 h2 using fderiv_comp y h1 h2
  rw [heq.fderiv_eq]
  -- differentiate the product
  have hg1 : ContDiffAt ℝ 1 (fderiv ℝ g) (τ x) := hg.fderiv_right (m := 1) (by norm_num)
  have hτ1 : ContDiffAt ℝ 1 (fderiv ℝ τ) x := hτ.fderiv_right (m := 1) (by norm_num)
  have hc : HasFDerivAt (fun y => fderiv ℝ g (τ y))
      ((fderiv ℝ (fderiv ℝ g) (τ x)).comp (fderiv ℝ τ x)) x :=
    (hg1.differentiableAt one_ne_zero).hasFDerivAt.comp x
      ((hτ.differentiableAt (by norm_num)).hasFDerivAt)
  have hd : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) x) x :=
    (hτ1.differentiableAt one_ne_zero).hasFDerivAt
  have h := hc.clm_comp hd
  rw [h.fderiv]
  simp [hcrit]

/-- **Chart independence of the Hessian at a critical point.** For a chart `φ` of a submanifold
and a reparametrization `τ`, if `f ∘ φ` is critical at `τ x`, then the Hessian of `f` in the chart
`φ ∘ τ` at `x` is the Hessian in the chart `φ` at `τ x`, on the pushed-forward vectors. -/
theorem hessian_reparam_of_critical {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G → ℝ} {φ : E → G} {τ : F → E} {x : F} (hf : ContDiffAt ℝ 2 f (φ (τ x)))
    (hφ : ContDiffAt ℝ 2 φ (τ x)) (hτ : ContDiffAt ℝ 2 τ x)
    (hcrit : (fderiv ℝ f (φ (τ x))).comp (fderiv ℝ φ (τ x)) = 0) (v : F) :
    fderiv ℝ (fderiv ℝ (fun y => f (φ (τ y)))) x v v =
      fderiv ℝ (fderiv ℝ (fun w => f (φ w))) (τ x) (fderiv ℝ τ x v) (fderiv ℝ τ x v) := by
  have hg : ContDiffAt ℝ 2 (fun w => f (φ w)) (τ x) := hf.comp (τ x) hφ
  have hcrit' : fderiv ℝ (fun w => f (φ w)) (τ x) = 0 := by
    rw [show (fun w => f (φ w)) = f ∘ φ from rfl,
      fderiv_comp (τ x) (hf.differentiableAt (by norm_num)) (hφ.differentiableAt (by norm_num))]
    exact hcrit
  exact fderiv_fderiv_comp_of_critical (g := fun w => f (φ w)) hg hτ hcrit' v v

end MathlibExt.Analysis.Calculus.CriticalHessian
