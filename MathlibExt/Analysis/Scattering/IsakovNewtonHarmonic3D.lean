/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsakovMonotonicityExclusion3D

/-!
# The Newtonian kernel is weakly harmonic away from its pole (AH86, rung 4)

`Φ(x - y) = 1/(4π|x - y|)` has `div ∇Φ(· - y) = 0` on `ℝ³ \ {y}`, so for every `C¹` test function
`e` with compact support not containing `y`, `∫ ∇e · ∇Φ(· - y) = 0`. With the correction of
`IsakovSingularSolution3D` this is what makes `G = Φ(· - y) + V_y` a weak solution of
`div(γ ∇G) = 0` away from the pole.

* `psi`, `gradFund_apply`: `∇Φ(x - y) = ψ(x) (x - y)` with `ψ = -(4π)² Φ(· - y)³`.
* `hasFDerivAt_psi`, `hasFDerivAt_gradFund_coord`: the derivatives, from `hasFDerivAt_fundSol_sub`.
* `div_gradFund_eq_zero`: `∑ᵢ ∂ᵢ (∂ᵢ Φ(· - y)) = 0` at every `x ≠ y`.
* `integral_fderiv_gradFund_eq_zero`: the weak harmonicity, by integration by parts in each
  coordinate (`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.IsakovNewtonHarmonic3D

open MeasureTheory Filter Topology Metric Set Real
open MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D
open MathlibExt.Analysis.Scattering.IsakovMonotonicityExclusion3D

/-- The radial factor `ψ = -(4π)² Φ(· - y)³ = -1/(4π |x - y|³)` of `∇Φ(· - y)`. -/
def psi (y x : R3) : ℝ := -((4 * π) ^ 2 * fundSol (x - y) ^ 3)

theorem gradFund_apply (y x : R3) (i : Fin 3) : gradFund y x i = psi y x * (x - y) i := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [gradFund]
  have h0 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  simp only [gradFund, psi, fundSol, PiLp.smul_apply, smul_eq_mul]
  field_simp

/-- The derivative coefficient `-(4π)² · 3 Φ(x - y)²`. -/
def psiCoef (y x : R3) : ℝ := -((4 * π) ^ 2 * (3 * fundSol (x - y) ^ 2))

theorem hasFDerivAt_psi (y x : R3) (hx : x ≠ y) :
    HasFDerivAt (psi y) (psiCoef y x • innerSL ℝ (gradFund y x)) x := by
  have h := ((hasFDerivAt_fundSol_sub hx).pow 3).const_mul ((4 * π) ^ 2) |>.neg
  have hfun : psi y = -fun z => (4 * π) ^ 2 * fundSol (z - y) ^ 3 := by
    funext z; simp [psi]
  rw [hfun]
  refine h.congr_fderiv ?_
  ext v; simp [psiCoef, nsmul_eq_mul]; ring

theorem hasFDerivAt_gradFund_coord (y x : R3) (hx : x ≠ y) (i : Fin 3) :
    HasFDerivAt (fun z => gradFund y z i)
      ((psi y x) • (EuclideanSpace.proj i : R3 →L[ℝ] ℝ) +
        (x - y) i • (psiCoef y x • innerSL ℝ (gradFund y x))) x := by
  have hp : HasFDerivAt (fun z : R3 => (z - y) i) (EuclideanSpace.proj i : R3 →L[ℝ] ℝ) x := by
    have := (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt (x := x)
    exact this.sub_const (y i) |>.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp)
  have := (hasFDerivAt_psi y x hx).mul hp
  simp only [funext (gradFund_apply y · i)]
  convert this using 1

/-- `∂ᵢ (∂ᵢ Φ(· - y))(x)` in closed form. -/
theorem fderiv_gradFund_coord_single (y x : R3) (hx : x ≠ y) (i : Fin 3) :
    fderiv ℝ (fun z => gradFund y z i) x (EuclideanSpace.single i 1) =
      psi y x + (x - y) i * (psiCoef y x * gradFund y x i) := by
  rw [(hasFDerivAt_gradFund_coord y x hx i).fderiv]
  simp [EuclideanSpace.inner_single_right]

/-- **`ΔΦ = 0` off the pole:** `∑ᵢ ∂ᵢ (∂ᵢ Φ(· - y))(x) = 0` for `x ≠ y`. -/
theorem div_gradFund_eq_zero (y x : R3) (hx : x ≠ y) :
    ∑ i : Fin 3, fderiv ℝ (fun z => gradFund y z i) x (EuclideanSpace.single i 1) = 0 := by
  rw [Finset.sum_congr rfl fun i _ => fderiv_gradFund_coord_single y x hx i]
  simp only [gradFund_apply]
  have h0 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hn : ∑ i : Fin 3, (x - y) i ^ 2 = ‖x - y‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
  have hsum : ∑ i : Fin 3, (psi y x + (x - y) i * (psiCoef y x * (psi y x * (x - y) i))) =
      psi y x * (3 + psiCoef y x * ∑ i : Fin 3, (x - y) i ^ 2) := by
    simp only [Fin.sum_univ_three]; ring
  rw [hsum, hn]
  unfold psiCoef fundSol
  field_simp
  ring

/-! ### Weak harmonicity -/

theorem continuousAt_gradFund {y x : R3} (hx : x ≠ y) : ContinuousAt (gradFund y) x := by
  have : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  unfold gradFund
  fun_prop (disch := simp [this])

theorem continuousAt_psi {y x : R3} (hx : x ≠ y) : ContinuousAt (psi y) x := by
  have : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  unfold psi fundSol
  fun_prop (disch := simp [this])

theorem continuousAt_psiCoef {y x : R3} (hx : x ≠ y) : ContinuousAt (psiCoef y) x := by
  have : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  unfold psiCoef fundSol
  fun_prop (disch := simp [this])

/-- A function vanishing off a compact `K` and continuous on `K` is integrable. -/
theorem integrable_of_continuousOn_compact {h : R3 → ℝ} {K : Set R3} (hK : IsCompact K)
    (hc : ContinuousOn h K) (h0 : ∀ x ∉ K, h x = 0) : Integrable h :=
  (hc.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero h0

/-- **Weak harmonicity of the Newtonian kernel off its pole.** For a `C¹` function `e` with
compact support whose closed support avoids `y`, `∫ ∇e · ∇Φ(· - y) = 0`. -/
theorem integral_fderiv_gradFund_eq_zero {y : R3} {e : R3 → ℝ} (he : ContDiff ℝ 1 e)
    (hc : HasCompactSupport e) (hy : y ∉ tsupport e) :
    ∫ x, fderiv ℝ e x (gradFund y x) = 0 := by
  set K := tsupport e
  have hK : IsCompact K := hc
  have hKy : ∀ x ∈ K, x ≠ y := fun x hx h => hy (h ▸ hx)
  have hde : Continuous (fderiv ℝ e) := he.continuous_fderiv one_ne_zero
  have hdiff : ∀ x, DifferentiableAt ℝ e x := fun x => he.differentiable one_ne_zero x
  have hfe : ∀ x ∉ K, fderiv ℝ e x = 0 := fun x hx => fderiv_of_notMem_tsupport ℝ hx
  have he0 : ∀ x ∉ K, e x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  set v : Fin 3 → R3 := fun i => EuclideanSpace.single i 1
  -- the three integrands, all supported in `K`
  have hI1 : ∀ i : Fin 3, Integrable (fun x => gradFund y x i * fderiv ℝ e x (v i)) := by
    intro i
    refine integrable_of_continuousOn_compact hK (fun x hx => ?_) (fun x hx => by simp [hfe x hx])
    exact (((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.continuousAt.comp
      (continuousAt_gradFund (hKy x hx))).mul
      ((ContinuousLinearMap.apply ℝ ℝ (v i)).continuous.continuousAt.comp
        hde.continuousAt)).continuousWithinAt
  have hcoord : ∀ i : Fin 3, ∀ x ∈ K, fderiv ℝ (fun z => gradFund y z i) x (v i) * e x =
      (psi y x + (x - y) i * (psiCoef y x * gradFund y x i)) * e x := fun i x hx => by
    rw [fderiv_gradFund_coord_single y x (hKy x hx) i]
  have hI2 : ∀ i : Fin 3,
      Integrable (fun x => fderiv ℝ (fun z => gradFund y z i) x (v i) * e x) := by
    intro i
    refine integrable_of_continuousOn_compact hK ?_ (fun x hx => by simp [he0 x hx])
    refine ContinuousOn.congr (f := fun x => (psi y x + (x - y) i * (psiCoef y x * gradFund y x i))
      * e x) (fun x hx => ContinuousAt.continuousWithinAt ?_) (fun x hx => hcoord i x hx)
    have hxy := hKy x hx
    have hg : ContinuousAt (fun x => gradFund y x i) x :=
      (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.continuousAt.comp (continuousAt_gradFund hxy)
    have hs : ContinuousAt (fun x : R3 => (x - y) i) x :=
      (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.continuousAt.comp
        (continuousAt_id.sub continuousAt_const)
    exact ((continuousAt_psi hxy).add (hs.mul ((continuousAt_psiCoef hxy).mul hg))).mul
      he.continuous.continuousAt
  have hI3 : ∀ i : Fin 3, Integrable (fun x => gradFund y x i * e x) := by
    intro i
    refine integrable_of_continuousOn_compact hK (fun x hx => ?_) (fun x hx => by simp [he0 x hx])
    exact (((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.continuousAt.comp
      (continuousAt_gradFund (hKy x hx))).mul he.continuous.continuousAt).continuousWithinAt
  -- expand `∇e · ∇Φ` in coordinates
  have hexp : ∀ x,
      fderiv ℝ e x (gradFund y x) = ∑ i : Fin 3, gradFund y x i * fderiv ℝ e x (v i) := by
    intro x
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (gradFund y x)]
    simp [map_sum, v, EuclideanSpace.basisFun_apply]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => hI1 i]
  -- integrate by parts in each coordinate
  have hibp : ∀ i : Fin 3, ∫ x, gradFund y x i * fderiv ℝ e x (v i) =
      -∫ x, fderiv ℝ (fun z => gradFund y z i) x (v i) * e x := by
    intro i
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hI2 i) (hI1 i) (hI3 i)
      (fun x hx => ?_) (fun x _ => hdiff x)
    exact (hasFDerivAt_gradFund_coord y x (hKy x hx) i).differentiableAt
  simp_rw [hibp]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => hI2 i, neg_eq_zero]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · simp only [Pi.zero_apply, ← Finset.sum_mul]
    rw [show (∑ i : Fin 3, fderiv ℝ (fun z => gradFund y z i) x (v i)) = 0 from
      div_gradFund_eq_zero y x (hKy x hx), zero_mul]
  · simp [he0 x hx]

end MathlibExt.Analysis.Scattering.IsakovNewtonHarmonic3D
