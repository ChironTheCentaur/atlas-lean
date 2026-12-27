/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D

/-!
# The `q` identity (Theorem A, q step, rung Q6a)

The Step 0 integrand of `(f₁, Df₁, f₂, Df₂)` splits into a magnetic part and a `q` part
(`stepZeroIntegrand_eq_mag_add_q`):

* `qPart = (g₀¹ − g₀²) f₁f₂ − Σⱼ (gⱼ¹ − gⱼ²)(Df₁ⱼ f₂ + f₁ Df₂ⱼ)` (the weak pairing of `q₁ − q₂` with
  `f₁f₂`, `q = g₀ + Σⱼ ∂ⱼ gⱼ`, when `Dfᵢ` is the gradient of `fᵢ`);
* `magPart = Σⱼ i Hⱼ (f₁ Df₂ⱼ − f₂ Df₁ⱼ) + Σⱼ (A¹ⱼ² − A²ⱼ²) f₁f₂`, `H = A¹ − A²`.

For a CGO pair `u₁ = e^{x·ζ}f₁`, `u₂ = e^{−x·ζ}f₂` at `ζ = τU(e₁+ie₂)` the `q` pairing over `B` is
then (`habQ_identity`)

`∫_B qPart = ∫_B stepZero(u₁,u₂) + 2iτ ∫_B (U(e₁+ie₂)·H) f₁f₂ − ∫_B magPart`.

The exponentials cancel in `qPart`, so it carries no `τ`. No estimate is made here (Q6b-Q6e).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D

open MeasureTheory Metric
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The `q` part of the Step 0 integrand: the weak pairing density of `q₁ − q₂` with `f₁f₂`. -/
def qPart (P₁ P₂ : MagPot) (f₁ : R3 → ℂ) (Df₁ : Fin 3 → R3 → ℂ) (f₂ : R3 → ℂ)
    (Df₂ : Fin 3 → R3 → ℂ) (x : R3) : ℂ :=
  (P₁.g0 x - P₂.g0 x) * (f₁ x * f₂ x) -
    ∑ j, (P₁.g j x - P₂.g j x) * (Df₁ j x * f₂ x + f₁ x * Df₂ j x)

/-- The magnetic part of the Step 0 integrand. -/
def magPart (P₁ P₂ : MagPot) (f₁ : R3 → ℂ) (Df₁ : Fin 3 → R3 → ℂ) (f₂ : R3 → ℂ)
    (Df₂ : Fin 3 → R3 → ℂ) (x : R3) : ℂ :=
  (∑ j, Complex.I * potDiff P₁ P₂ j x * (f₁ x * Df₂ j x - f₂ x * Df₁ j x)) +
    ∑ j, ((P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2) * (f₁ x * f₂ x)

theorem stepZeroIntegrand_eq_mag_add_q (P₁ P₂ : MagPot) (f₁ : R3 → ℂ) (Df₁ : Fin 3 → R3 → ℂ)
    (f₂ : R3 → ℂ) (Df₂ : Fin 3 → R3 → ℂ) (x : R3) :
    stepZeroIntegrand P₁ P₂ f₁ Df₁ f₂ Df₂ x =
      magPart P₁ P₂ f₁ Df₁ f₂ Df₂ x + qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x := by
  simp only [stepZeroIntegrand, magPart, qPart, potDiff, Fin.sum_univ_three]
  ring

/-- The `q` part of a CGO pair is that of its amplitudes: the exponentials cancel. -/
theorem qPart_cgo_rot (P₁ P₂ : MagPot) (τ : ℝ) (U : Rot) (f₁ : R3 → ℂ)
    (Df₁ : Fin 3 → R3 → ℂ) (f₂ : R3 → ℂ) (Df₂ : Fin 3 → R3 → ℂ) (x : R3) :
    qPart P₁ P₂ (cgoU τ (rotHabFrame U) f₁) (cgoG τ (rotHabFrame U) f₁ Df₁)
        (cgoU τ (rotHabFrame U).neg f₂) (cgoG τ (rotHabFrame U).neg f₂ Df₂) x =
      qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x := by
  have he := habCGOExp_mul_neg τ (rotHabFrame U) x
  simp only [qPart, cgoU, cgoG, habZeta_neg, Fin.sum_univ_three]
  linear_combination
    ((P₁.g0 x - P₂.g0 x) * (f₁ x * f₂ x) -
      ((P₁.g 0 x - P₂.g 0 x) * (Df₁ 0 x * f₂ x + f₁ x * Df₂ 0 x) +
        (P₁.g 1 x - P₂.g 1 x) * (Df₁ 1 x * f₂ x + f₁ x * Df₂ 1 x) +
          (P₁.g 2 x - P₂.g 2 x) * (Df₁ 2 x * f₂ x + f₁ x * Df₂ 2 x))) * he

/-- **Q6a: the `q` identity.** For a CGO pair `u₁ = e^{x·ζ}f₁`, `u₂ = e^{−x·ζ}f₂` at
`ζ = τU(e₁+ie₂)`, with the four integrands integrable on `B`,
`∫_B qPart(f₁,f₂) = ∫_B stepZero(u₁,u₂) + 2iτ ∫_B (U(e₁+ie₂)·H) f₁f₂ − ∫_B magPart(f₁,f₂)`. -/
theorem habQ_identity (P₁ P₂ : MagPot) (τ : ℝ) (U : Rot)
    {f₁ f₂ : R3 → ℂ} {Df₁ Df₂ : Fin 3 → R3 → ℂ}
    (hm : Integrable (fun x => jDot U (potDiff P₁ P₂) x * (f₁ x * f₂ x)) μB)
    (hmag : Integrable (magPart P₁ P₂ f₁ Df₁ f₂ Df₂) μB)
    (hq : Integrable (qPart P₁ P₂ f₁ Df₁ f₂ Df₂) μB) :
    ∫ x, qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB =
      (∫ x, stepZeroIntegrand P₁ P₂ (cgoU τ (rotHabFrame U) f₁) (cgoG τ (rotHabFrame U) f₁ Df₁)
          (cgoU τ (rotHabFrame U).neg f₂) (cgoG τ (rotHabFrame U).neg f₂ Df₂) x ∂μB) +
        2 * Complex.I * τ * (∫ x, jDot U (potDiff P₁ P₂) x * (f₁ x * f₂ x) ∂μB) -
        ∫ x, magPart P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB := by
  have hpt : ∀ x, stepZeroIntegrand P₁ P₂ (cgoU τ (rotHabFrame U) f₁)
      (cgoG τ (rotHabFrame U) f₁ Df₁) (cgoU τ (rotHabFrame U).neg f₂)
      (cgoG τ (rotHabFrame U).neg f₂ Df₂) x =
      -2 * Complex.I * τ * (jDot U (potDiff P₁ P₂) x * (f₁ x * f₂ x)) +
        (magPart P₁ P₂ f₁ Df₁ f₂ Df₂ x + qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x) := by
    intro x
    rw [stepZero_cgo_rot, stepZeroIntegrand_eq_mag_add_q]
    simp only [jDot, potDiff]
    ring
  simp only [hpt]
  rw [integral_add (f := fun x => -2 * Complex.I * τ * (jDot U (potDiff P₁ P₂) x * (f₁ x * f₂ x)))
    (g := fun x => magPart P₁ P₂ f₁ Df₁ f₂ Df₂ x + qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x)
    (hm.const_mul _) (hmag.add hq), integral_add hmag hq, integral_const_mul]
  ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D
