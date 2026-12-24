/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Inversion transport of the 3D conductivity energy (AH96, rung 1)

AH96 reduces 3D Calderón with an inaccessible part on the plane `{x 1 = 0}` together with a cap of
the sphere `∂B_ρ(0)` to the two-plane cube theorem of AH77, by the inversion `K = inversion p r`
centred at the point `p = (ρ, 0, 0)` of the sphere. This file proves the pieces of that reduction
that do not depend on any Calderón machinery.

* **Conformality.** `fderiv K x = λ(x) • (reflection)` with `λ(x) = (r / ‖x - p‖)²`
  (Mathlib's `hasFDerivAt_inversion`), so `⟪DK v, DK w⟫ = λ² ⟪v, w⟫` and `|det DK| = λ³`.
* **Gradient transport.** `⟪∇(u ∘ K), ∇(φ ∘ K)⟫ = λ² ⟪∇u, ∇φ⟫ ∘ K`.
* **Exact energy invariance (no Kelvin weight in the conductivity form).** With the transformed
  conductivity `invCond p r γ y = λ(y) · γ (K y)`,
  `∫_{K Ω} invCond γ ⟪∇(u∘K), ∇(φ∘K)⟫ = ∫_Ω γ ⟪∇u, ∇φ⟫` for every measurable `Ω ∌ p` and every
  `u, φ` differentiable on `Ω`. The factors cancel because `λ(x) λ(K x) = 1`.
* **Geometry.** `K` maps the sphere `‖x‖ = ρ` minus `p` into the plane `{y 0 = ρ - r²/(2ρ)}`,
  the open ball into `{y 0 < ρ - r²/(2ρ)}`, the exterior into `{y 0 > ρ - r²/(2ρ)}`, and fixes
  the plane `{x 1 = 0}` (which contains `p`).

Everything is stated for real-valued `u, φ, γ`; no integrability is needed for the energy identity
because both sides are set integrals of pointwise-equal functions after the change of variables.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D

open MeasureTheory EuclideanGeometry
open scoped RealInnerProductSpace

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The conformal factor `λ(x) = (r / ‖x - p‖)²` of `inversion p r` at `x`. -/
def invFactor (p : E3) (r : ℝ) (x : E3) : ℝ := (r / dist x p) ^ 2

/-- The transformed conductivity `γ̃(y) = λ(y) · γ (K y)` for `K = inversion p r`. -/
def invCond (p : E3) (r : ℝ) (γ : E3 → ℝ) (y : E3) : ℝ :=
  invFactor p r y * γ (inversion p r y)

section Conformal

variable {p x : E3} {r : ℝ}

theorem invFactor_pos (hr : r ≠ 0) (hx : x ≠ p) : 0 < invFactor p r x := by
  unfold invFactor
  have hd : 0 < dist x p := dist_pos.mpr hx
  positivity

/-- `λ(x) · λ(K x) = 1`. -/
theorem invFactor_mul_invFactor_inversion (hr : r ≠ 0) (hx : x ≠ p) :
    invFactor p r x * invFactor p r (inversion p r x) = 1 := by
  unfold invFactor
  rw [dist_inversion_center]
  have hd : dist x p ≠ 0 := dist_ne_zero.mpr hx
  field_simp

/-- The reflection part of `fderiv (inversion p r) x` is self-adjoint and isometric. -/
private lemma inner_reflection_reflection (K : Submodule ℝ E3) (v w : E3) :
    ⟪(K.reflection : E3 →L[ℝ] E3) v, (K.reflection : E3 →L[ℝ] E3) w⟫ = ⟪v, w⟫ :=
  K.reflection.inner_map_map v w

private lemma inner_reflection_left (K : Submodule ℝ E3) (v w : E3) :
    ⟪(K.reflection : E3 →L[ℝ] E3) v, w⟫ = ⟪v, (K.reflection : E3 →L[ℝ] E3) w⟫ := by
  have h := K.reflection.inner_map_map v (K.reflection w)
  rw [K.reflection_reflection] at h
  exact h

/-- Conformality: `⟪DK v, DK w⟫ = λ(x)² ⟪v, w⟫`. -/
theorem inner_fderiv_inversion (v w : E3) :
    ⟪fderiv ℝ (inversion p r) x v, fderiv ℝ (inversion p r) x w⟫ =
      invFactor p r x ^ 2 * ⟪v, w⟫ := by
  rw [fderiv_inversion]
  simp only [smul_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [inner_reflection_reflection]
  unfold invFactor
  ring

/-- `DK` is self-adjoint: `⟪DK v, w⟫ = ⟪v, DK w⟫`. -/
theorem inner_fderiv_inversion_left (v w : E3) :
    ⟪fderiv ℝ (inversion p r) x v, w⟫ = ⟪v, fderiv ℝ (inversion p r) x w⟫ := by
  rw [fderiv_inversion]
  simp only [smul_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [inner_reflection_left]

/-- `|det DK| = λ³` in dimension 3. -/
theorem abs_det_fderiv_inversion :
    |(fderiv ℝ (inversion p r) x).det| = invFactor p r x ^ 3 := by
  rw [fderiv_inversion]
  set K : Submodule ℝ E3 := (ℝ ∙ (x - p))ᗮ
  have hdet : ((invFactor p r x) • (K.reflection : E3 →L[ℝ] E3)).det =
      invFactor p r x ^ 3 * LinearMap.det K.reflection.toLinearMap := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      finrank_euclideanSpace, Fintype.card_fin]
    rfl
  have hlam : (r / dist x p) ^ 2 = invFactor p r x := rfl
  rw [hlam, hdet, Submodule.det_reflection, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow,
    mul_one]
  unfold invFactor
  rw [abs_of_nonneg (by positivity)]

end Conformal

section Gradient

variable {p x : E3} {r : ℝ}

/-- Chain rule for the gradient through an inversion: `∇(f ∘ K)(x) = DK_x (∇f (K x))`. -/
theorem gradient_comp_inversion (hx : x ≠ p) {f : E3 → ℝ}
    (hf : DifferentiableAt ℝ f (inversion p r x)) :
    gradient (f ∘ inversion p r) x =
      fderiv ℝ (inversion p r) x (gradient f (inversion p r x)) := by
  have hK : HasFDerivAt (inversion p r) (fderiv ℝ (inversion p r) x) x := by
    have h := hasFDerivAt_inversion (c := p) (R := r) hx
    rwa [← h.fderiv] at h
  have hcomp := hf.hasFDerivAt.comp x hK
  refine (ext_inner_right ℝ fun v => ?_)
  rw [gradient, hcomp.fderiv, InnerProductSpace.toDual_symm_apply, inner_fderiv_inversion_left,
    gradient, InnerProductSpace.toDual_symm_apply]
  rfl

/-- Gradient transport: `⟪∇(f∘K), ∇(g∘K)⟫(x) = λ(x)² ⟪∇f, ∇g⟫(K x)`. -/
theorem inner_gradient_comp_inversion (hx : x ≠ p) {f g : E3 → ℝ}
    (hf : DifferentiableAt ℝ f (inversion p r x)) (hg : DifferentiableAt ℝ g (inversion p r x)) :
    ⟪gradient (f ∘ inversion p r) x, gradient (g ∘ inversion p r) x⟫ =
      invFactor p r x ^ 2 * ⟪gradient f (inversion p r x), gradient g (inversion p r x)⟫ := by
  rw [gradient_comp_inversion hx hf, gradient_comp_inversion hx hg, inner_fderiv_inversion]

end Gradient

section Energy

variable {p : E3} {r : ℝ}

/-- **Exact conformal invariance of the 3D conductivity energy under inversion.**
For `K = inversion p r` (`r ≠ 0`), every measurable `Ω` not containing the pole `p`, every
conductivity `γ`, and all `u, φ` differentiable at the points of `Ω`,
`∫_{K Ω} γ̃ ⟪∇(u∘K), ∇(φ∘K)⟫ = ∫_Ω γ ⟪∇u, ∇φ⟫` with `γ̃ = invCond p r γ = λ · γ ∘ K`.
In 3D the conductivity form needs no Kelvin weight: `u ↦ u ∘ K` maps solutions to solutions. -/
theorem setIntegral_invCond_energy (hr : r ≠ 0) {Ω : Set E3} (hΩ : MeasurableSet Ω)
    (hp : p ∉ Ω) (γ u φ : E3 → ℝ) (hu : ∀ x ∈ Ω, DifferentiableAt ℝ u x)
    (hφ : ∀ x ∈ Ω, DifferentiableAt ℝ φ x) :
    ∫ y in inversion p r '' Ω,
        invCond p r γ y * ⟪gradient (u ∘ inversion p r) y, gradient (φ ∘ inversion p r) y⟫ =
      ∫ x in Ω, γ x * ⟪gradient u x, gradient φ x⟫ := by
  have hne : ∀ x ∈ Ω, x ≠ p := fun x hx h => hp (h ▸ hx)
  have hder : ∀ x ∈ Ω, HasFDerivWithinAt (inversion p r) (fderiv ℝ (inversion p r) x) Ω x :=
    fun x hx => by
      have h := hasFDerivAt_inversion (c := p) (R := r) (hne x hx)
      rw [← h.fderiv] at h
      exact h.hasFDerivWithinAt
  have hinj : Set.InjOn (inversion p r) Ω := (inversion_injective p hr).injOn
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hΩ hder hinj]
  refine setIntegral_congr_fun hΩ fun x hx => ?_
  have hxp := hne x hx
  have hKx : inversion p r x ≠ p := fun h => hxp ((inversion_eq_center hr).mp h)
  have hKK : inversion p r (inversion p r x) = x := inversion_inversion p hr x
  have hu' : DifferentiableAt ℝ u (inversion p r (inversion p r x)) := by rw [hKK]; exact hu x hx
  have hφ' : DifferentiableAt ℝ φ (inversion p r (inversion p r x)) := by rw [hKK]; exact hφ x hx
  simp only [smul_eq_mul]
  rw [abs_det_fderiv_inversion, inner_gradient_comp_inversion hKx hu' hφ', invCond, hKK]
  have h1 := invFactor_mul_invFactor_inversion hr hxp
  have : invFactor p r x ^ 3 * (invFactor p r (inversion p r x) *
      (invFactor p r (inversion p r x) ^ 2)) = 1 := by
    calc _ = (invFactor p r x * invFactor p r (inversion p r x)) ^ 3 := by ring
      _ = 1 := by rw [h1, one_pow]
  calc invFactor p r x ^ 3 * (invFactor p r (inversion p r x) * γ x *
        (invFactor p r (inversion p r x) ^ 2 * ⟪gradient u x, gradient φ x⟫))
      = (invFactor p r x ^ 3 * (invFactor p r (inversion p r x) *
          (invFactor p r (inversion p r x) ^ 2))) * (γ x * ⟪gradient u x, gradient φ x⟫) := by
        ring
    _ = γ x * ⟪gradient u x, gradient φ x⟫ := by rw [this, one_mul]

end Energy

section Geometry

/-- The pole `p₊ = (ρ, 0, 0)`. -/
def capPole (ρ : ℝ) : E3 := EuclideanSpace.single 0 ρ

/-- The image plane level `c = ρ - r² / (2ρ)` of the sphere `‖x‖ = ρ` under `inversion p₊ r`. -/
def capPlaneLevel (ρ r : ℝ) : ℝ := ρ - r ^ 2 / (2 * ρ)

private lemma capPole_apply (ρ : ℝ) (i : Fin 3) : capPole ρ i = if i = 0 then ρ else 0 := by
  fin_cases i <;> simp [capPole]

private lemma norm_sq_eq_coords (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma dist_capPole_sq (ρ : ℝ) (x : E3) :
    dist x (capPole ρ) ^ 2 = ‖x‖ ^ 2 - 2 * ρ * x 0 + ρ ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, norm_sq_eq_coords]
  simp only [PiLp.sub_apply, capPole_apply, Real.norm_eq_abs, sq_abs]
  simp
  ring

/-- Coordinates of the inversion: `(K x) i = p i + λ(x) (x i - p i)`. -/
theorem inversion_apply_coord (p : E3) (r : ℝ) (x : E3) (i : Fin 3) :
    inversion p r x i = p i + (r / dist x p) ^ 2 * (x i - p i) := by
  simp [inversion, add_comm]

/-- `K = inversion p₊ r` fixes the plane `{x 1 = 0}` through the pole. -/
theorem inversion_capPole_coord_one_eq_zero {ρ r : ℝ} {x : E3} (hx : x 1 = 0) :
    inversion (capPole ρ) r x 1 = 0 := by
  rw [inversion_apply_coord, capPole_apply, hx]
  simp

/-- First coordinate of `K x` in terms of `‖x‖`: with `d² = ‖x - p₊‖²`,
`(K x) 0 - c = r² (‖x‖² - ρ²) / (2ρ d²)`. -/
theorem inversion_capPole_coord_zero_sub_level {ρ r : ℝ} (hρ : 0 < ρ) {x : E3}
    (hx : x ≠ capPole ρ) :
    inversion (capPole ρ) r x 0 - capPlaneLevel ρ r =
      r ^ 2 * (‖x‖ ^ 2 - ρ ^ 2) / (2 * ρ * dist x (capPole ρ) ^ 2) := by
  have hd : dist x (capPole ρ) ≠ 0 := dist_ne_zero.mpr hx
  have h0 : capPole ρ 0 = ρ := by simp [capPole]
  rw [inversion_apply_coord, h0, capPlaneLevel]
  have hsq := dist_capPole_sq ρ x
  field_simp
  rw [hsq]
  ring

/-- `K` maps the sphere `‖x‖ = ρ` (minus the pole) into the plane `{y 0 = ρ - r²/(2ρ)}`. -/
theorem inversion_capPole_sphere {ρ r : ℝ} (hρ : 0 < ρ) {x : E3} (hx : ‖x‖ = ρ)
    (hxp : x ≠ capPole ρ) : inversion (capPole ρ) r x 0 = capPlaneLevel ρ r := by
  have h := inversion_capPole_coord_zero_sub_level (r := r) hρ hxp
  rw [hx, sub_self, mul_zero, zero_div] at h
  linarith

/-- `K` maps the open ball `‖x‖ < ρ` into the half-space `{y 0 < ρ - r²/(2ρ)}`. -/
theorem inversion_capPole_ball {ρ r : ℝ} (hρ : 0 < ρ) (hr : r ≠ 0) {x : E3} (hx : ‖x‖ < ρ) :
    inversion (capPole ρ) r x 0 < capPlaneLevel ρ r := by
  have hxp : x ≠ capPole ρ := by
    rintro rfl
    have : ‖capPole ρ‖ = ρ := by simp [capPole, abs_of_pos hρ]
    linarith
  have h := inversion_capPole_coord_zero_sub_level (r := r) hρ hxp
  have hd : 0 < dist x (capPole ρ) := dist_pos.mpr hxp
  have hnum : r ^ 2 * (‖x‖ ^ 2 - ρ ^ 2) < 0 := by
    have hr2 : 0 < r ^ 2 := by positivity
    have : ‖x‖ ^ 2 < ρ ^ 2 := by
      have := norm_nonneg x
      nlinarith
    nlinarith
  have hden : 0 < 2 * ρ * dist x (capPole ρ) ^ 2 := by positivity
  have : r ^ 2 * (‖x‖ ^ 2 - ρ ^ 2) / (2 * ρ * dist x (capPole ρ) ^ 2) < 0 :=
    div_neg_of_neg_of_pos hnum hden
  linarith

/-- `K` maps the exterior `‖x‖ > ρ` (minus the pole) into `{y 0 > ρ - r²/(2ρ)}`. -/
theorem inversion_capPole_exterior {ρ r : ℝ} (hρ : 0 < ρ) (hr : r ≠ 0) {x : E3} (hx : ρ < ‖x‖) :
    capPlaneLevel ρ r < inversion (capPole ρ) r x 0 := by
  have hxp : x ≠ capPole ρ := by
    rintro rfl
    have : ‖capPole ρ‖ = ρ := by simp [capPole, abs_of_pos hρ]
    linarith
  have h := inversion_capPole_coord_zero_sub_level (r := r) hρ hxp
  have hd : 0 < dist x (capPole ρ) := dist_pos.mpr hxp
  have hnum : 0 < r ^ 2 * (‖x‖ ^ 2 - ρ ^ 2) := by
    have hr2 : 0 < r ^ 2 := by positivity
    have : ρ ^ 2 < ‖x‖ ^ 2 := by nlinarith
    nlinarith
  have hden : 0 < 2 * ρ * dist x (capPole ρ) ^ 2 := by positivity
  have : 0 < r ^ 2 * (‖x‖ ^ 2 - ρ ^ 2) / (2 * ρ * dist x (capPole ρ) ^ 2) := div_pos hnum hden
  linarith

/-- The antipode `q_* = (-ρ, 0, 0)` lands on the edge line `{y 0 = c, y 1 = 0}` of the two image
planes. (The Kelvin route needs no hypothesis on `q_*`; this records where it goes.) -/
theorem inversion_capPole_antipode {ρ r : ℝ} (hρ : 0 < ρ) :
    inversion (capPole ρ) r (EuclideanSpace.single 0 (-ρ)) 0 = capPlaneLevel ρ r ∧
      inversion (capPole ρ) r (EuclideanSpace.single 0 (-ρ)) 1 = 0 := by
  have hnorm : ‖(EuclideanSpace.single 0 (-ρ) : E3)‖ = ρ := by simp [abs_of_pos hρ]
  have hne : (EuclideanSpace.single 0 (-ρ) : E3) ≠ capPole ρ := by
    intro h
    have := congrArg (fun v : E3 => v 0) h
    simp [capPole] at this
    linarith
  exact ⟨inversion_capPole_sphere hρ hnorm hne,
    inversion_capPole_coord_one_eq_zero (by simp)⟩

end Geometry

end MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D
