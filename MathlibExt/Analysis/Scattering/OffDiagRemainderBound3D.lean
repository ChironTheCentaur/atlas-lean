/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D
public import MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D

/-!
# Off-diagonal Schur operators satisfy the remainder hypothesis

`PerturbedOperatorNormH12Stability3D` (#1577) proves `H^{-1/2} → H^{1/2}` stability of the
frozen launch operator under a hypothesis `RemainderBound R R' ε`: `R` and its adjoint `R'` map
`L²(ℝ³)` to `H¹(ℝ³)` (weight `jw^{1/2} = (1 + |ξ|²)^{1/2}`) with norm at most `ε`.
This file proves that hypothesis for the off-diagonal operators of #1550,
`R u (x) = ∫ c(x, y) |x - y|⁻² u(y) dy`.

* **F1, weight bridge.** `halfW² = 1 + |ξ|² ≤ 1 + π² |ξ|² = (halfWeight 1)²`, so the
  weighted bounds of #1548 (`wSq_le_of_weak`, weight `√(λ + π² |ξ|²)` at `λ = 1`) give the
  `halfW` bounds (`wInt_halfW_of_halfWeight`, `wSq_halfW_le_halfWeight`).
* **F2, realization.** `offDiag_remainderBound`: if `c` and its transpose
  `(x, y) ↦ c(y, x)` are both `OffDiagAmplitude`s with constants `C₀, C₁, D` (so `c` is `C¹`
  off the diagonal in **both** variables), then `RemainderBound R R' ε` holds with `R` the
  operator of `c`, `R'` the operator of its transpose (its `L²` adjoint) and
  `ε = 4 π D √((D C₀)² + 3 (C₁ + 2 C₀)² / 4)`. This is `O(D)` only at fixed `C₁`: after
  localising with a cut-off of gradient `M / D`, `C₁` grows like `M C₀ / D`
  (`offDiagAmplitude_cutAmp`'s `C₁ + 4 M C₀`), so then `ε = O(1)`, not small.

## Scope

* The adjoint needs the derivative of `c` in its **second** variable, through the transposed
  amplitude `h₂`; #1550's one-sided `abs_re_inner_le` already asks for the same `h₂`.
* `OffDiagAmplitude` has support `|x - y| < D` only: one localisation scale, no sum over balls.
* The transpose carries the same constants `C₀, C₁, D`, as #1550's `inner_op_transpose` asks.
* Neither #1550's operators nor this file identifies any operator as the curved-minus-frozen
  remainder of a lens cap: this is the model statement that such remainders satisfy the
  hypothesis, not a theorem about caps. #1575's series operators (F3) are not covered.

## References

* M. Reed, B. Simon, *Methods of Modern Mathematical Physics II*, Section IX.1.
* I. Schur, *J. reine angew. Math.* 140 (1911) (Schur test, used in #1550).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.OffDiagRemainderBound3D

open MeasureTheory Real
open scoped ComplexInnerProductSpace SchwartzMap
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
open MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D
open MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D

/-- `L²(ℝ³; ℂ)`. -/
local notation "L2" => Lp (α := E3) ℂ 2

/-! ## F1: the weight bridge -/

theorem halfW_sq (ξ : E3) : halfW ξ ^ 2 = jw ξ := by
  rw [halfW, ← Real.sqrt_eq_rpow, Real.sq_sqrt (jw_pos ξ).le]

theorem halfW_sq_le_halfWeight_sq (ξ : E3) : halfW ξ ^ 2 ≤ halfWeight 1 ξ ^ 2 := by
  rw [halfW_sq, halfWeight, Real.sq_sqrt (by positivity), jw]
  have h1 : (1 : ℝ) ≤ π ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  nlinarith [sq_nonneg ‖ξ‖]

theorem wInt_halfW_of_halfWeight {G : L2} (hG : WInt (halfWeight 1) G) : WInt halfW G := by
  refine hG.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact ((measurable_halfW.pow_const 2).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable G).norm.pow 2))
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (halfW_sq_le_halfWeight_sq ξ) (by positivity)

theorem wSq_halfW_le_halfWeight {G : L2} (hG : WInt (halfWeight 1) G) :
    wSq halfW G ≤ wSq (halfWeight 1) G :=
  integral_mono (wInt_halfW_of_halfWeight hG) hG fun ξ =>
    mul_le_mul_of_nonneg_right (halfW_sq_le_halfWeight_sq ξ) (by positivity)

/-- **Weak `L² → H¹` bounds give the `halfW` bound.** If `‖R u‖ ≤ K₀ ‖u‖` and the weak
coordinate derivatives of `R u` are bounded by `K₁ ‖u‖`, then
`∫ jw |𝓕(R u)|² ≤ (K₀² + 3 K₁² / 4) ‖u‖²`. -/
theorem halfW_bound_of_weak (R : L2 →ₗ[ℂ] L2) {K₀ K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (hR0 : ∀ u, ‖R u‖ ≤ K₀ * ‖u‖)
    (hW : ∀ j u (ψ : 𝓢(E3, ℂ)), ‖⟪(LineDeriv.lineDerivOp (ej j) ψ).toLp 2, R u⟫‖ ≤
      K₁ * ‖u‖ * ‖ψ.toLp 2‖) (u : L2) :
    WInt halfW (fourierOf R u) ∧
      wSq halfW (fourierOf R u) ≤ (√(K₀ ^ 2 + 3 * K₁ ^ 2 / 4) * ‖u‖) ^ 2 := by
  have h := wSq_le_of_weak zero_le_one (R u) (C := fun _ => K₁ * ‖u‖) (fun _ => by positivity)
    (fun j ψ => hW j u ψ)
  refine ⟨wInt_halfW_of_halfWeight h.1, (wSq_halfW_le_halfWeight h.1).trans (h.2.trans ?_)⟩
  rw [Fin.sum_univ_three, mul_pow (√_), Real.sq_sqrt (by positivity)]
  have h0 : ‖R u‖ ^ 2 ≤ (K₀ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR0 u) 2
  nlinarith

/-! ## F2: off-diagonal Schur operators -/

variable {c : E3 → E3 → ℝ} {c' : E3 → E3 → (E3 →L[ℝ] ℝ)} {C₀ C₁ D : ℝ}

/-- The constant `ε = 4 π D √((D C₀)² + 3 (C₁ + 2 C₀)² / 4)`. -/
def eps (C₀ C₁ D : ℝ) : ℝ := 4 * π * D * √((D * C₀) ^ 2 + 3 * (C₁ + 2 * C₀) ^ 2 / 4)

theorem eps_nonneg_of (h : OffDiagAmplitude c c' C₀ C₁ D) : 0 ≤ eps C₀ C₁ D := by
  have := h.D_pos; have := pi_pos; unfold eps; positivity

/-- One operator of #1550 maps `L²` to `H¹` with norm at most `eps C₀ C₁ D`. -/
theorem offDiag_halfW_bound (h : OffDiagAmplitude c c' C₀ C₁ D) (u : L2) :
    WInt halfW (fourierOf h.op.toLinearMap u) ∧
      wSq halfW (fourierOf h.op.toLinearMap u) ≤ (eps C₀ C₁ D * ‖u‖) ^ 2 := by
  have hD := h.D_pos
  have hC₀ := h.C₀_nonneg
  have hC₁ := h.C₁_nonneg
  have hπ := pi_pos
  have key := halfW_bound_of_weak h.op.toLinearMap (K₀ := 4 * π * D ^ 2 * C₀)
    (K₁ := 4 * π * D * (C₁ + 2 * C₀)) (by positivity) h.norm_op_le
    (fun j u ψ => by simpa [ej] using h.weak_bound (ej j) u ψ) u
  have e : √((4 * π * D ^ 2 * C₀) ^ 2 + 3 * (4 * π * D * (C₁ + 2 * C₀)) ^ 2 / 4) =
      eps C₀ C₁ D := by
    rw [eps, ← Real.sqrt_sq (by positivity : 0 ≤ 4 * π * D), ← Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    congr 1; ring
  rwa [e] at key

/-- **F2.** If `c` and its transpose are off-diagonal amplitudes with the same constants, the
operator of `c` and its `L²` adjoint (the operator of the transpose) satisfy #1577's
`RemainderBound` with `ε = eps C₀ C₁ D` (`O(D)` at fixed `C₁` only, see the module doc). -/
theorem offDiag_remainderBound {c₂' : E3 → E3 → (E3 →L[ℝ] ℝ)} (h : OffDiagAmplitude c c' C₀ C₁ D)
    (h₂ : OffDiagAmplitude (fun x y => c y x) c₂' C₀ C₁ D) :
    RemainderBound h.op.toLinearMap h₂.op.toLinearMap (eps C₀ C₁ D) where
  adjoint u v := h.inner_op_transpose h₂ u v
  nonneg := eps_nonneg_of h
  int u := (offDiag_halfW_bound h u).1
  bound u := (offDiag_halfW_bound h u).2
  int' u := (offDiag_halfW_bound h₂ u).1
  bound' u := (offDiag_halfW_bound h₂ u).2

/-- **`H^{-1/2} → H^{1/2}` for #1550's operators**, via #1577's `RemainderBound.halfSobolev`. -/
theorem offDiag_halfSobolev {c₂' : E3 → E3 → (E3 →L[ℝ] ℝ)} (h : OffDiagAmplitude c c' C₀ C₁ D)
    (h₂ : OffDiagAmplitude (fun x y => c y x) c₂' C₀ C₁ D) (f : L2) :
    Integrable (fun ξ : E3 => halfW ξ * nsq (Lp.fourierTransformₗᵢ E3 ℂ (h.op f)) ξ) ∧
      ∫ ξ, halfW ξ * nsq (Lp.fourierTransformₗᵢ E3 ℂ (h.op f)) ξ ≤
        eps C₀ C₁ D ^ 2 * ∫ ξ, nsq (Lp.fourierTransformₗᵢ E3 ℂ f) ξ / halfW ξ :=
  (offDiag_remainderBound h h₂).halfSobolev f

end MathlibExt.Analysis.Scattering.OffDiagRemainderBound3D
