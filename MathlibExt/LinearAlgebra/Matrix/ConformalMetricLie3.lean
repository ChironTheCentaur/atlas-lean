/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lie derivative of a conformally Euclidean metric along `½ g⁻¹ w` (`AH79B` rung 2b glue)

For a conformally Euclidean metric `g = e^{2μ} δ` on `ℝ³` and a covector field `w`, the vector
field `V = ½ g⁻¹ w = ½ e^{-2μ} w` has

`(L_V g)_{ij} = ½ (∂_i w_j + ∂_j w_i) - Γ^k_{ij} w_k`,
`Γ^k_{ij} = δ_{ik} ∂_j μ + δ_{jk} ∂_i μ - δ_{ij} ∂_k μ`,

that is `L_V g = ∇^s w` (the symmetrised covariant derivative of `w` for the Levi-Civita
connection of `g`). This is the form in which the tensor-tomography step (`AH84`) delivers its
conclusion `f = ∇^s w`, and `metricLie` is the form in which the `AH92` wiring consumes it.

The conductivity whose metric is `e^{2μ} δ` in dimension three is `e^{μ} δ`
(`adjugate (e^{μ} • 1) = e^{2μ} • 1`).

Everything here is pointwise calculus and needs only Mathlib and
`AdjugateLinearizedMetric3`.

## Main definitions

* `confMetric μ = fun x => e^{2μ(x)} • 1`, `confCond μ = fun x => e^{μ(x)} • 1`.
* `partialAt μ x k = ∂_k μ (x)`, `covPartial w x i j = ∂_i w_j (x)` (`fderiv` along `e_i`).
* `confChristoffelW μ w x`: the matrix `(Γ^k_{ij}(x) w_k(x))_{ij}`, written with the sum over `k`
  as in `AH84`.
* `confSymGrad μ w x = ½ (∂_i w_j + ∂_j w_i) - Γ^k_{ij} w_k`: the matrix `∇^s w` of `AH84`.
* `fieldOfCovector μ w = fun x => (½ e^{-2μ(x)}) • w x`: the vector field `½ g⁻¹ w`.

## Main results

* `adjugate_confCond`: `adjugate (confCond μ x) = confMetric μ x`.
* `metricLie_fieldOfCovector`: `metricLie (fieldOfCovector μ w) (confMetric μ) x =
  confSymGrad μ w x` where `μ` and `w` are differentiable at `x`.
* `metricLie_adjugate_confCond`: the same with the metric written as `adjugate ∘ confCond μ`,
  the form `AH92`'s `TensorTomographyPotential` takes.
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.Matrix.ConformalMetricLie3

open _root_.Matrix
open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3

/-- Points (and vectors, and covectors) of `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The conformally Euclidean metric `e^{2μ} δ`. -/
noncomputable def confMetric (μ : E3 → ℝ) (x : E3) : M3 := Real.exp (2 * μ x) • (1 : M3)

/-- The isotropic conductivity `e^{μ} δ`, whose metric (`adjugate`) is `e^{2μ} δ`. -/
noncomputable def confCond (μ : E3 → ℝ) (x : E3) : M3 := Real.exp (μ x) • (1 : M3)

/-- `∂_k μ (x)`. -/
noncomputable def partialAt (μ : E3 → ℝ) (x : E3) (k : Fin 3) : ℝ :=
  fderiv ℝ μ x (EuclideanSpace.single k 1)

/-- `∂_i w_j (x)` for a covector field `w`. -/
noncomputable def covPartial (w : E3 → E3) (x : E3) (i j : Fin 3) : ℝ :=
  fderiv ℝ (fun z => w z j) x (EuclideanSpace.single i 1)

/-- `Γ^k_{ij} w_k` for the metric `e^{2μ} δ`, with
`Γ^k_{ij} = δ_{ik} ∂_j μ + δ_{jk} ∂_i μ - δ_{ij} ∂_k μ`. -/
noncomputable def confChristoffelW (μ : E3 → ℝ) (w : E3 → E3) (x : E3) : M3 :=
  Matrix.of fun i j => ∑ k : Fin 3,
    ((if i = k then partialAt μ x j else 0) + (if j = k then partialAt μ x i else 0) -
      (if i = j then partialAt μ x k else 0)) * w x k

/-- `∇^s w = ½ (∂_i w_j + ∂_j w_i) - Γ^k_{ij} w_k` for the metric `e^{2μ} δ`. -/
noncomputable def confSymGrad (μ : E3 → ℝ) (w : E3 → E3) (x : E3) : M3 :=
  Matrix.of (fun i j => (1 / 2 : ℝ) * (covPartial w x i j + covPartial w x j i)) -
    confChristoffelW μ w x

/-- The vector field `½ g⁻¹ w = ½ e^{-2μ} w` attached to the covector field `w`. -/
noncomputable def fieldOfCovector (μ : E3 → ℝ) (w : E3 → E3) (x : E3) : E3 :=
  ((1 / 2 : ℝ) * Real.exp (-(2 * μ x))) • w x

theorem adjugate_confCond (μ : E3 → ℝ) (x : E3) :
    adjugate (confCond μ x) = confMetric μ x := by
  rw [confCond, confMetric, adjugate_smul, adjugate_one, Fintype.card_fin]
  congr 1
  rw [show (3 - 1 : ℕ) = 2 by rfl, ← Real.exp_nat_mul]
  push_cast
  ring_nf

/-- `fderiv μ x v = Σ_k v_k ∂_k μ (x)`. -/
theorem fderiv_apply_eq_sum (μ : E3 → ℝ) (x v : E3) :
    fderiv ℝ μ x v = ∑ k : Fin 3, v k * partialAt μ x k := by
  have hv : v = ∑ k : Fin 3, v k • EuclideanSpace.single k (1 : ℝ) := by
    ext m
    fin_cases m <;> simp [Fin.sum_univ_three, EuclideanSpace.single]
  conv_lhs => rw [hv, map_sum]
  simp [partialAt, map_smul]

/-- **`L_{½ g⁻¹ w} g = ∇^s w` for `g = e^{2μ} δ`.** -/
theorem metricLie_fieldOfCovector {μ : E3 → ℝ} {w : E3 → E3} {x : E3}
    (hμ : DifferentiableAt ℝ μ x) (hw : DifferentiableAt ℝ w x) :
    metricLie (fieldOfCovector μ w) (confMetric μ) x = confSymGrad μ w x := by
  -- derivative of the conformal factor of the metric
  have hg : ∀ i j : Fin 3, HasFDerivAt (fun z => confMetric μ z i j)
      ((1 : M3) i j • (Real.exp (2 * μ x) * 2) • fderiv ℝ μ x) x := fun i j => by
    have h2 : HasFDerivAt (fun z => 2 * μ z) ((2 : ℝ) • fderiv ℝ μ x) x :=
      hμ.hasFDerivAt.const_mul 2
    have he := h2.exp
    have : (fun z => confMetric μ z i j) = fun z => (1 : M3) i j * Real.exp (2 * μ z) := by
      funext z; simp [confMetric, Matrix.smul_apply, mul_comm]
    rw [this]
    convert he.const_mul ((1 : M3) i j) using 1
    rw [smul_smul, smul_smul]
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  -- derivative of the components of `V = ½ e^{-2μ} w`
  have hV : ∀ a : Fin 3, HasFDerivAt (fun z => fieldOfCovector μ w z a)
      (((1 / 2 : ℝ) * Real.exp (-(2 * μ x))) •
          (fderiv ℝ (fun z => w z a) x) +
        (w x a * ((1 / 2 : ℝ) * (Real.exp (-(2 * μ x)) * (-2)))) • fderiv ℝ μ x) x := fun a => by
    have hwa : HasFDerivAt (fun z => w z a) (fderiv ℝ (fun z => w z a) x) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) a).differentiableAt.comp x hw).hasFDerivAt
    have h2 : HasFDerivAt (fun z => -(2 * μ z)) (-((2 : ℝ) • fderiv ℝ μ x)) x :=
      (hμ.hasFDerivAt.const_mul 2).neg
    have hc : HasFDerivAt (fun z => (1 / 2 : ℝ) * Real.exp (-(2 * μ z)))
        ((1 / 2 : ℝ) • (Real.exp (-(2 * μ x)) • -((2 : ℝ) • fderiv ℝ μ x))) x :=
      h2.exp.const_mul _
    have hm := hc.mul hwa
    have : (fun z => fieldOfCovector μ w z a) =
        fun z => (1 / 2 : ℝ) * Real.exp (-(2 * μ z)) * w z a := by
      funext z; simp [fieldOfCovector]
    rw [this]
    convert hm using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul,
      neg_apply]
    ring
  ext i j
  simp only [metricLie, dirDerivMat, jacMat, confSymGrad, confChristoffelW, Matrix.add_apply,
    Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    (hg _ _).fderiv, (hV _).fderiv]
  simp only [confMetric, Matrix.smul_apply, smul_eq_mul, smul_apply,
    add_apply, fieldOfCovector, map_smul, fderiv_apply_eq_sum μ x (w x),
    covPartial, partialAt, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.one_apply, Real.exp_neg] <;> field_simp <;> ring

/-- The same identity with the metric written as `adjugate ∘ confCond μ`. -/
theorem metricLie_adjugate_confCond {μ : E3 → ℝ} {w : E3 → E3} {x : E3}
    (hμ : DifferentiableAt ℝ μ x) (hw : DifferentiableAt ℝ w x) :
    metricLie (fieldOfCovector μ w) (fun z => adjugate (confCond μ z)) x = confSymGrad μ w x := by
  have : (fun z => adjugate (confCond μ z)) = confMetric μ := funext (adjugate_confCond μ)
  rw [this]
  exact metricLie_fieldOfCovector hμ hw

end MathlibExt.LinearAlgebra.Matrix.ConformalMetricLie3
