/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pulling a kernel operator back to a scattering box (tensor rigidity, KernelToBox step 1)

The scattering box of `ScatBoxPartition3D` (rung 4a) at base `c = (x_j, y_j)` uses the coordinates
`X = (x - x_j) / x_j²`, `Y = (y - y_j) / x_j`. Here `boxMap t c Z = c + D_t Z` with
`D_t = diag(t², t, t)` (`t = x_j`) is the inverse chart, and

* `boxMap_eq`, `boxMap_injective`: the explicit map and its injectivity;
* `diagLin`, `det_diagLin`, `integral_comp_diagLin`: any diagonal `diag(d₀, d₁, d₂)` (the launch
  rescale `D(z)` in whichever chart `B1` uses), Jacobian `|d₀ d₁ d₂|`;
* `det_boxLin`: `det D_t = t⁴`;
* `integral_boxMap`: `∫ f (boxMap t c Z) dZ = (t⁴)⁻¹ ∫ f`;
* `integral_kernel_boxMap` (headline): for a kernel operator `N u (z) = ∫ K z y · u y dy`,
  `N u (boxMap t c Z) = ∫ t⁴ K (boxMap t c Z) (boxMap t c Y) · u (boxMap t c Y) dY`.
  So the box kernel is `k_j(Z, Y) = t⁴ K(boxMap Z, boxMap Y)`, the Jacobian `x_j⁴` of the ruling.
* `boxMap_sub`: `boxMap Z - boxMap Y = D_t (Z - Y)`, the box distance of a pair.

## Scope

Only the change of variables. The tensor frame `V ⊗ V`, the `L2F` weight `x^{2r-4}`, the
comparison with the frozen kernel at the base point's own bend (NormalFreezeOwn) and the ray
bounds are later steps (`herglotz-d1/t3-scat-4f/kernel2box/PAPER_CHECK_K2B.md`).

No mathematical novelty is claimed. The route follows P. Stefanov, G. Uhlmann, A. Vasy,
*Inverting the local geodesic X-ray transform on tensors*, J. Anal. Math. 136 (2018).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.KernelToBox3D

open MeasureTheory

/-- The model space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The diagonal scale `(t², t, t)` of a box at height `t`. -/
def boxScale (t : ℝ) : Fin 3 → ℝ := ![t ^ 2, t, t]

/-- A diagonal linear map `diag(d₀, d₁, d₂)` (the launch rescale `D(z)` in any chart). -/
def diagLin (d : Fin 3 → ℝ) : E3 →ₗ[ℝ] E3 :=
  Matrix.toEuclideanLin (Matrix.diagonal d)

theorem diagLin_apply (d : Fin 3 → ℝ) (Z : E3) (i : Fin 3) : diagLin d Z i = d i * Z i := by
  simp [diagLin, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]

theorem det_diagLin (d : Fin 3 → ℝ) : LinearMap.det (diagLin d) = d 0 * d 1 * d 2 := by
  rw [diagLin, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin,
    Matrix.det_diagonal, Fin.prod_univ_three]

/-- Change of variables for `diag(d)` with `d₀ d₁ d₂ ≠ 0`, for every `g`. -/
theorem integral_comp_diagLin {d : Fin 3 → ℝ} (hd : d 0 * d 1 * d 2 ≠ 0) (g : E3 → ℝ) :
    ∫ Z, g (diagLin d Z) = |d 0 * d 1 * d 2|⁻¹ * ∫ y, g y := by
  have hL : LinearMap.det (diagLin d) ≠ 0 := by rwa [det_diagLin]
  set e : E3 ≃L[ℝ] E3 :=
    (LinearMap.equivOfDetNeZero (diagLin d) hL).toContinuousLinearEquiv with he
  have hcoe : (e : E3 → E3) = diagLin d := rfl
  have hme : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hmap : Measure.map e volume = ENNReal.ofReal |(LinearMap.det (diagLin d))⁻¹| • volume := by
    rw [hcoe]; exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL
  calc ∫ Z, g (diagLin d Z) = ∫ Z, g (e Z) := rfl
    _ = ∫ y, g y ∂(Measure.map e volume) := (hme.integral_map g).symm
    _ = |d 0 * d 1 * d 2|⁻¹ * ∫ y, g y := by
      rw [hmap, integral_smul_measure, det_diagLin, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_inv, smul_eq_mul]

/-- The linear part `D_t = diag(t², t, t)` of the box chart's inverse. -/
def boxLin (t : ℝ) : E3 →ₗ[ℝ] E3 := diagLin (boxScale t)

/-- The inverse box chart `Z ↦ c + D_t Z`. -/
def boxMap (t : ℝ) (c : E3) (Z : E3) : E3 := c + boxLin t Z

theorem boxLin_apply (t : ℝ) (Z : E3) (i : Fin 3) : boxLin t Z i = boxScale t i * Z i :=
  diagLin_apply _ _ _

theorem boxMap_eq (t : ℝ) (c Z : E3) (i : Fin 3) :
    boxMap t c Z i = c i + boxScale t i * Z i := by
  simp [boxMap, boxLin_apply]

theorem det_boxLin (t : ℝ) : LinearMap.det (boxLin t) = t ^ 4 := by
  rw [boxLin, det_diagLin]
  simp [boxScale]
  ring

theorem det_boxLin_ne_zero {t : ℝ} (ht : t ≠ 0) : LinearMap.det (boxLin t) ≠ 0 := by
  rw [det_boxLin]; positivity

/-- Change of variables for a linear map with nonzero determinant, for every `g`. -/
theorem integral_comp_boxLin {t : ℝ} (ht : t ≠ 0) (g : E3 → ℝ) :
    ∫ Z, g (boxLin t Z) = (t ^ 4)⁻¹ * ∫ y, g y := by
  have hd : boxScale t 0 * boxScale t 1 * boxScale t 2 = t ^ 4 := by simp [boxScale]; ring
  rw [boxLin, integral_comp_diagLin (by rw [hd]; positivity), hd, abs_of_pos (by positivity)]

/-- `∫ f (boxMap t c Z) dZ = (t⁴)⁻¹ ∫ f`. -/
theorem integral_boxMap {t : ℝ} (ht : t ≠ 0) (c : E3) (f : E3 → ℝ) :
    ∫ Z, f (boxMap t c Z) = (t ^ 4)⁻¹ * ∫ y, f y := by
  have h := integral_comp_boxLin ht (fun w => f (c + w))
  rw [integral_add_left_eq_self (fun y => f y) c] at h
  exact h

/-- **Kernel pull-back (headline).** For `N u z = ∫ K z y · u y dy`, the box kernel is
`t⁴ K (boxMap Z) (boxMap Y)`, with no hypothesis on `K` or `u`. -/
theorem integral_kernel_boxMap {t : ℝ} (ht : t ≠ 0) (c : E3) (K : E3 → E3 → ℝ) (u : E3 → ℝ)
    (Z : E3) :
    ∫ y, K (boxMap t c Z) y * u y =
      ∫ Y, t ^ 4 * K (boxMap t c Z) (boxMap t c Y) * u (boxMap t c Y) := by
  have h := integral_boxMap ht c (fun y => K (boxMap t c Z) y * u y)
  have h4 : (t ^ 4 : ℝ) ≠ 0 := by positivity
  simp_rw [mul_assoc, integral_const_mul, h]
  field_simp

/-- The difference of two box points is the box scale of the difference. -/
theorem boxMap_sub (t : ℝ) (c Y Z : E3) : boxMap t c Z - boxMap t c Y = boxLin t (Z - Y) := by
  simp [boxMap, map_sub]

/-! ## The concrete true normal operator (function version; END_THEOREM_PLAN 23:05Z) -/

/-- **The true normal operator `N = B_F^* χ² B_F`, read at the launch base point.** For a launch
cutoff `χ`, the launch tensor `p z λ θ` (in the application `symPair (fam.vel z λ θ 0)`, the
frame-component launch `launchDir λ θ` of 5d's `Launch`) and the curve transform `b z λ θ`
(`fam.BF F u z λ θ`, carrying the conjugation `e^{F/x(γ) - F/x(z)}`):
`N u (z) = ∫_{-π}^{π} ∫_ℝ χ(λ)² · b(z, λ, θ) · p(z, λ, θ) dλ dθ`, Lebesgue in `(λ, θ)`, no
launch Jacobian (`LaunchSphereCoV3D.lintegral_sphere_time_launch` gives the sphere form, weight
`(1 + λ²) χ²`). This is the operator whose frozen kernel is `frozenNormalKernel`. The `CLM`
wrapper on `L2F` is "Assemble solenoidal bound"'s; 5d's `Nt` is instantiated with it. -/
def normalFn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (χ : ℝ → ℝ)
    (p : E3 → ℝ → ℝ → V) (b : E3 → ℝ → ℝ → ℂ) (z : E3) : V :=
  ∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ l : ℝ, ((χ l ^ 2 : ℝ) * b z l θ : ℂ) • p z l θ

/-- `N` is linear in the transform (so it vanishes when `B_F u` does: route (b)'s fact 1). -/
theorem normalFn_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (χ : ℝ → ℝ)
    (p : E3 → ℝ → ℝ → V) (z : E3) : normalFn χ p (fun _ _ _ => 0) z = 0 := by
  simp [normalFn]

end MathlibExt.Analysis.Scattering.KernelToBox3D
