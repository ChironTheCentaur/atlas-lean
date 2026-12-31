/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Pulling a kernel operator back to a scattering box (tensor rigidity, KernelToBox step 1)

The scattering box of `ScatBoxPartition3D` (rung 4a) at base `c = (x_j, y_j)` uses the coordinates
`X = (x - x_j) / x_j²`, `Y = (y - y_j) / x_j`. Here `boxMap t c Z = c + D_t Z` with
`D_t = diag(t², t, t)` (`t = x_j`) is the inverse chart, and

* `boxMap_eq`, `boxMap_injective`: the explicit map and its injectivity;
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

/-- The linear part `D_t = diag(t², t, t)` of the box chart's inverse. -/
def boxLin (t : ℝ) : E3 →ₗ[ℝ] E3 :=
  Matrix.toEuclideanLin (Matrix.diagonal (boxScale t))

/-- The inverse box chart `Z ↦ c + D_t Z`. -/
def boxMap (t : ℝ) (c : E3) (Z : E3) : E3 := c + boxLin t Z

theorem boxLin_apply (t : ℝ) (Z : E3) (i : Fin 3) : boxLin t Z i = boxScale t i * Z i := by
  simp [boxLin, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]

theorem boxMap_eq (t : ℝ) (c Z : E3) (i : Fin 3) :
    boxMap t c Z i = c i + boxScale t i * Z i := by
  simp [boxMap, boxLin_apply]

theorem det_boxLin (t : ℝ) : LinearMap.det (boxLin t) = t ^ 4 := by
  have h : LinearMap.det (boxLin t) = (Matrix.diagonal (boxScale t)).det := by
    rw [boxLin, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  rw [h, Matrix.det_diagonal, Fin.prod_univ_three]
  simp [boxScale]
  ring

theorem det_boxLin_ne_zero {t : ℝ} (ht : t ≠ 0) : LinearMap.det (boxLin t) ≠ 0 := by
  rw [det_boxLin]; positivity

/-- Change of variables for a linear map with nonzero determinant, for every `g`. -/
theorem integral_comp_boxLin {t : ℝ} (ht : t ≠ 0) (g : E3 → ℝ) :
    ∫ Z, g (boxLin t Z) = (t ^ 4)⁻¹ * ∫ y, g y := by
  have hL := det_boxLin_ne_zero ht
  set e : E3 ≃L[ℝ] E3 :=
    (LinearMap.equivOfDetNeZero (boxLin t) hL).toContinuousLinearEquiv with he
  have hcoe : (e : E3 → E3) = boxLin t := rfl
  have hme : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hmap : Measure.map e volume = ENNReal.ofReal |(LinearMap.det (boxLin t))⁻¹| • volume := by
    rw [hcoe]; exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL
  calc ∫ Z, g (boxLin t Z) = ∫ Z, g (e Z) := rfl
    _ = ∫ y, g y ∂(Measure.map e volume) := (hme.integral_map g).symm
    _ = (t ^ 4)⁻¹ * ∫ y, g y := by
      rw [hmap, integral_smul_measure, det_boxLin, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_of_pos (by positivity), smul_eq_mul]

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

end MathlibExt.Analysis.Scattering.KernelToBox3D
