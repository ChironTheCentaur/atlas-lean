/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D

/-!
# The amplitude product (Theorem A, A1a)

For the CGO pair of `J(r, U)` the amplitudes are `a₁ = e^{iv·x} χ₁ e^{-iΦ(g₁)}` (frame `F(U)`,
potential `P₁`, twisted by `v = −2πr U e₃`) and `a₂ = χ₂ e^{-iΦ(−g₂)}` (frame `F(U).neg`, potential
`−A₂`), with `Φ = cauchyPhase (U(e₁+ie₂))`. Where `χ₁ = χ₂ = 1` their product is
`e^{-iΦ(g₁ − g₂)} E` (`E = jKer r U`), so the amplitude error term of `habJ_identity` vanishes on
`B` with `gₛ = g₁ − g₂`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticAmpProd3D

open MeasureTheory Metric
open scoped InnerProductSpace
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D

/-- `Φ(−g) = −Φ(g)`. -/
theorem cauchyPhase_neg (ζ0 : Fin 3 → ℂ) (g : R3 → ℂ) (x : R3) :
    cauchyPhase ζ0 (fun y => -g y) x = -cauchyPhase ζ0 g x := by
  have h := cauchyPhase_const_mul ζ0 (-1) g x
  simp only [neg_one_mul] at h
  exact h

/-- The twist is `E`: `e^{i⟨v, x⟩} = jKer r U x` for `v = −2πr U e₃`. -/
theorem jKer_eq_twist (r : ℝ) (U : Rot) (x : R3) :
    jKer r U x =
      Complex.exp (Complex.I * ((⟪-(2 * Real.pi * r) • rotU U (bv 2), x⟫_ℝ : ℝ) : ℂ)) := by
  rw [jKer]; congr 1
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm x]
  push_cast; ring

/-- **The amplitude product.** Where `χ₁ x = χ₂ x = 1`:
`(E χ₁ e^{-iΦ(g₁)}) (χ₂ e^{-iΦ(−g₂)}) = e^{-iΦ(g₁ − g₂)} E`. -/
theorem amp_prod_eq (r : ℝ) (U : Rot) {g₁ g₂ χ₁ χ₂ : R3 → ℂ} (h₁ : Continuous g₁)
    (h₂ : Continuous g₂) {ρ : ℝ} (hρ₁ : ∀ z, ρ < ‖z‖ → g₁ z = 0)
    (hρ₂ : ∀ z, ρ < ‖z‖ → g₂ z = 0) {x : R3} (hχ₁ : χ₁ x = 1) (hχ₂ : χ₂ x = 1) :
    (jKer r U x * (χ₁ x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) g₁ x))) *
        (χ₂ x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (fun y => -g₂ y) x)) =
      Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (fun y => g₁ y - g₂ y) x) *
        jKer r U x := by
  rw [cauchyPhase_sub (isUnitCR_rotFrameZ U) h₁ h₂ hρ₁ hρ₂, cauchyPhase_neg, hχ₁, hχ₂]
  rw [show -Complex.I * (cauchyPhase (rotFrameZ U) g₁ x - cauchyPhase (rotFrameZ U) g₂ x) =
      -Complex.I * cauchyPhase (rotFrameZ U) g₁ x +
        -Complex.I * -cauchyPhase (rotFrameZ U) g₂ x by ring, Complex.exp_add]
  ring

/-- **The amplitude error term of `habJ_identity` vanishes** when `χ₁ = χ₂ = 1` on `B`. -/
theorem integral_amp_err_eq_zero (r : ℝ) (U : Rot) (G : R3 → ℂ) {g₁ g₂ χ₁ χ₂ : R3 → ℂ}
    (h₁ : Continuous g₁) (h₂ : Continuous g₂) {ρ : ℝ} (hρ₁ : ∀ z, ρ < ‖z‖ → g₁ z = 0)
    (hρ₂ : ∀ z, ρ < ‖z‖ → g₂ z = 0) (hχ₁ : ∀ x ∈ ball (0 : R3) 1, χ₁ x = 1)
    (hχ₂ : ∀ x ∈ ball (0 : R3) 1, χ₂ x = 1) :
    ∫ x, G x * ((jKer r U x * (χ₁ x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) g₁ x))) *
        (χ₂ x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (fun y => -g₂ y) x)) -
      Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (fun y => g₁ y - g₂ y) x) *
        jKer r U x) ∂μB = 0 := by
  rw [μB, setIntegral_congr_fun measurableSet_ball (g := fun _ => (0 : ℂ)) fun x hx => by
    simp only [amp_prod_eq r U h₁ h₂ hρ₁ hρ₂ (hχ₁ x hx) (hχ₂ x hx), sub_self, mul_zero]]
  simp

end MathlibExt.Analysis.Scattering.UnboundedMagneticAmpProd3D
